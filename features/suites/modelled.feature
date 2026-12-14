Feature: modelled

  The memory emitter: C functions as definitions over the shared model of
  memory that the kernel lane's lifter of compiled code also writes to.

  @UC-13 @open
  Scenario: The memory emitter writes each function of a C file it admits as a definition over the shared model of memory, with locals whose address is taken in a frame, direct calls answered through the imports map and each loop as a definition that spends fuel; on the C under tests/c every sampled call agrees with the original compiled by clang or makes no claim, a planted defect is seen, and lexlean check accepts the text; it asserts nothing about any other file
    Given the C under tests/c
    When python -m uorc agree runs on each file
    Then no sampled call differs from the original compiled by clang
    And each planted defect in tests/test_modelled.py is seen
    And lexlean check accepts each file's text in the shared prelude
