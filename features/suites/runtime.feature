Feature: runtime

  CInt, the model the lift translates C's integers into: a value of N bits is
  its two's complement pattern, a Nat below two to the N.

  @UC-10 @build
  Scenario: CInt, the model of C's integers as patterns below two to the width, answers as the declared dialect does on wrapping at the width, signed against unsigned order, division truncating toward zero, the sign of a remainder, a signed right shift, sign extension and the bitwise operators
    Given the model in app/src/CInt.lex.tex
    When prism-code check has Lean's kernel prove CInt.signed_division_truncates_toward_zero
    Then minus seven divided by two is minus three, and the other seven facts hold as stated
