Feature: signatures

  The signature table: what the C source says about every function, for a
  lifter of compiled code that has lost it. It lifts nothing and proves nothing.

  @UC-11 @open
  Scenario: The signature table gives, for each function of a C file under its own compile command, the names, C types, widths and signedness clang states, and the layout of each struct a signature mentions; it is measured against the C under tests/c and asserts nothing about any other file
    Given the C under tests/c and its compile command in tests/c/shapes.o.cmd
    When python -m uorc signatures --cmd tests/c/shapes.o.cmd --root tests/c --layouts runs
    Then tests/test_signatures.py finds each name, type, width, sign and field offset it expects
    And a width clang's AST does not state, such as an enum's, is written as null
