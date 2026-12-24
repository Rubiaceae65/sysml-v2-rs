//! Numbers as a model writes them, exactly.
//!
//! `LiteralInteger::value` is an `Integer` and `LiteralRational::value` a
//! `Real`: neither has a largest one, and `0.1` is not the nearest `f64`
//! to it. A number that an `i64` or an `f64` holds as it is written is
//! held in one; any other is held as its digits.

use crate::Value;

/// The one spelling of the decimal number `text` writes: its digits
/// without the zeros at either end, and `e` with the power of ten where
/// that is not zero. `1.500` and `15E-1` are both `15e-1`, and `0.0` is
/// `0`. Nothing for a text that writes no number, or one whose power of
/// ten is past an `i64`.
///
/// Two texts write one number exactly when this is the same for both:
/// a number other than zero is in one way only a whole number that does
/// not end in zero, times a power of ten.
pub fn decimal(text: &str) -> Option<String> {
    let (sign, unsigned) = match text.strip_prefix('-') {
        Some(rest) => ("-", rest),
        None => ("", text.strip_prefix('+').unwrap_or(text)),
    };
    let (mantissa, power) = match unsigned.split_once(['e', 'E']) {
        Some((mantissa, power)) => (mantissa, power.parse::<i64>().ok()?),
        None => (unsigned, 0),
    };
    let (whole, part) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let digits: String = whole.chars().chain(part.chars()).collect();
    if digits.is_empty() || !digits.bytes().all(|it| it.is_ascii_digit()) {
        return None;
    }
    let ending = digits.trim_end_matches('0');
    let kept = ending.trim_start_matches('0');
    if kept.is_empty() {
        return Some("0".to_string());
    }
    let dropped = i64::try_from(digits.len() - ending.len()).ok()?;
    let power = power
        .checked_sub(i64::try_from(part.len()).ok()?)?
        .checked_add(dropped)?;
    Some(match power {
        0 => format!("{sign}{kept}"),
        _ => format!("{sign}{kept}e{power}"),
    })
}

impl Value {
    /// The value of an `Integer` written in decimal digits, whatever its
    /// size. Nothing for a text that is no whole number.
    pub fn integer(text: &str) -> Option<Value> {
        let digits = text.strip_prefix('-').unwrap_or(text);
        if digits.is_empty() || !digits.bytes().all(|it| it.is_ascii_digit()) {
            return None;
        }
        Some(match text.parse() {
            Ok(int) => Value::Int(int),
            Err(_) => {
                let sign = if digits.len() < text.len() { "-" } else { "" };
                Value::Digits(format!("{sign}{}", digits.trim_start_matches('0')))
            }
        })
    }

    /// The value of a `Real` written as a decimal number: the `f64` whose
    /// own decimal digits are that number, or the digits where no `f64`
    /// is. Nothing for a text that writes no number.
    pub fn real(text: &str) -> Option<Value> {
        let exact = decimal(text);
        let near: Option<f64> = text.parse().ok();
        match (near, &exact) {
            (Some(real), Some(exact)) if real.is_finite() => Some(
                match decimal(&format!("{real:?}")).as_ref() == Some(exact) {
                    true => Value::Real(real),
                    false => Value::Digits(exact.clone()),
                },
            ),
            // `inf` is what a document writes for a number past every
            // `f64`, and it says no more
            (Some(real), None) => Some(Value::Real(real)),
            (_, Some(exact)) => Some(Value::Digits(exact.clone())),
            (None, None) => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_number_has_one_spelling() {
        for same in [
            &["1.5", "1.500", "15E-1", "01.5", "+1.5", "0.15e1"][..],
            &["0", "0.0", "00", "0e9", "-0.0"],
            &["250", "2.5e2", "25e1", "250.00"],
            &["-2", "-2.0", "-20e-1"],
        ] {
            let spelled: Vec<_> = same.iter().map(|it| decimal(it)).collect();
            assert!(spelled[0].is_some());
            assert!(spelled.iter().all(|it| *it == spelled[0]), "{spelled:?}");
        }
        let apart = ["1", "10", "0.1", "-1", "11", "1.01", "0"].map(decimal);
        for (at, one) in apart.iter().enumerate() {
            assert!(!apart[..at].contains(one), "{one:?}");
        }
        for none in [
            "",
            ".",
            "-",
            "1e",
            "e1",
            "1.2.3",
            "x",
            "1e99999999999999999999",
        ] {
            assert_eq!(decimal(none), None, "{none}");
        }
    }

    /// For numbers of every length and size: the number held is the number
    /// written, whichever way it is held.
    #[test]
    fn the_number_held_is_the_number_written() {
        let held = |value: Option<Value>| match value {
            Some(Value::Int(it)) => decimal(&it.to_string()),
            Some(Value::Real(it)) => decimal(&format!("{it:?}")),
            Some(Value::Digits(it)) => decimal(&it),
            other => panic!("{other:?}"),
        };
        let mut state = 20_261_225_u64;
        let mut digits = [0; 2];
        for _ in 0..4000 {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            let length = 1 + (state >> 8) as usize % 40;
            let all: String = (0..length)
                .map(|at| char::from(b'0' + ((state.rotate_left(at as u32 * 5)) % 10) as u8))
                .collect();
            let whole = Value::integer(&all);
            digits[0] += usize::from(matches!(whole, Some(Value::Digits(_))));
            assert_eq!(held(whole), decimal(&all), "{all}");
            let at = (state >> 20) as usize % (length + 1);
            let power = (state >> 30) as i64 % 700 - 350;
            let real = format!("{}.{}e{power}", &all[..at], &all[at..]);
            let value = Value::real(&real);
            digits[1] += usize::from(matches!(value, Some(Value::Digits(_))));
            assert_eq!(held(value), decimal(&real), "{real}");
        }
        assert!(
            digits.iter().all(|it| (500..3900).contains(it)),
            "{digits:?}"
        );
    }
}
