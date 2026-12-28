-- Card 75 · the sci-notation numeral — the exponent form lexes as ONE
-- Float literal. The S7 residual (the float rendering law, Card 56,
-- measured around it): before the card `1e18` died the parser's
-- 'Expected RightParen, got Identifier("e18")' — the mantissa-int
-- split, the lexer's [0-9]+ eating the mantissa and handing the
-- exponent tail to the identifier rule.
--
-- The pin's surface is the both-Luas-agree face only: values whose
-- %.14g goes exponential (1e18, 1e14, 1e+14 — the decimal exponent at
-- or above the 14 precision) and non-integral values (0.0015, 0.25,
-- 0.04). The integral-valued sci forms (2E10 -> lua5.4
-- 20000000000.0, luajit 20000000000) ride the ORACLE's own
-- integral-float split — lua5.4 appends .0 to an integral float,
-- luajit does not — and stay out of the pin (the fill_span_seal
-- lesson: a split needs a catalogued law, not a pin's silence).
--
-- Faces covered: the int mantissa (1e18, 4e-2), the frac mantissa
-- (1.5e-3, 2.5e-1), the capital-E face (2.5E-1), the explicit-plus
-- face (1e+14), the negative exponent (three spellings), and the
-- exponent sitting exactly at %.14g's precision switch (1e14).
print(1e18)
print(1e14)
print(1.5e-3)
print(2.5e-1)
print(4e-2)
print(2.5E-1)
print(1e+14)
