import TraceStart

open Gaps.Deterministic
namespace Exact
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

set_option synthInstance.maxSize 4096
theorem r01 : row 0 = (1, 92, 78, 39, some ((0,0,2),(0,1,2)), (1,1,1)) :=
  (checked_row s00 (by decide +kernel)).trans (by decide +kernel)

theorem s01 : state 1 = xs01.toFinset :=
  next_state s00 (letter_of_row r01) (by decide +kernel)

theorem r02 : row 1 = (2, 92, 72, 36, some ((0,0,1),(0,1,0)), (0,2,0)) :=
  (checked_row s01 (by decide +kernel)).trans (by decide +kernel)

theorem s02 : state 2 = xs02.toFinset :=
  next_state s01 (letter_of_row r02) (by decide +kernel)

theorem r03 : row 2 = (3, 85, 68, 34, some ((0,1,0),(1,2,2)), (0,1,2)) :=
  (checked_row s02 (by decide +kernel)).trans (by decide +kernel)

theorem s03 : state 3 = xs03.toFinset :=
  next_state s02 (letter_of_row r03) (by decide +kernel)

theorem r04 : row 3 = (4, 79, 62, 31, some ((0,0,1),(1,0,2)), (1,0,1)) :=
  (checked_row s03 (by decide +kernel)).trans (by decide +kernel)

theorem s04 : state 4 = xs04.toFinset :=
  next_state s03 (letter_of_row r04) (by decide +kernel)

theorem r05 : row 4 = (5, 68, 50, 25, some ((0,0,1),(1,1,2)), (2,0,2)) :=
  (checked_row s04 (by decide +kernel)).trans (by decide +kernel)

theorem s05 : state 5 = xs05.toFinset :=
  next_state s04 (letter_of_row r05) (by decide +kernel)

theorem r06 : row 5 = (6, 59, 42, 21, some ((0,0,2),(1,0,1)), (1,0,2)) :=
  (checked_row s05 (by decide +kernel)).trans (by decide +kernel)

theorem s06 : state 6 = xs06.toFinset :=
  next_state s05 (letter_of_row r06) (by decide +kernel)

theorem r07 : row 6 = (7, 53, 34, 17, some ((0,1,0),(1,0,0)), (1,0,2)) :=
  (checked_row s06 (by decide +kernel)).trans (by decide +kernel)

theorem s07 : state 7 = xs07.toFinset :=
  next_state s06 (letter_of_row r07) (by decide +kernel)

theorem r08 : row 7 = (8, 46, 30, 15, some ((0,0,2),(1,2,1)), (2,2,0)) :=
  (checked_row s07 (by decide +kernel)).trans (by decide +kernel)

theorem s08 : state 8 = xs08.toFinset :=
  next_state s07 (letter_of_row r08) (by decide +kernel)

theorem r09 : row 8 = (9, 41, 26, 13, some ((0,2,2),(0,1,1)), (0,0,0)) :=
  (checked_row s08 (by decide +kernel)).trans (by decide +kernel)

theorem s09 : state 9 = xs09.toFinset :=
  next_state s08 (letter_of_row r09) (by decide +kernel)

theorem r10 : row 9 = (10, 38, 24, 12, some ((0,0,1),(0,1,1)), (2,2,1)) :=
  (checked_row s09 (by decide +kernel)).trans (by decide +kernel)

theorem s10 : state 10 = xs10.toFinset :=
  next_state s09 (letter_of_row r10) (by decide +kernel)

theorem r11 : row 10 = (11, 36, 22, 11, some ((0,0,2),(1,1,0)), (1,1,0)) :=
  (checked_row s10 (by decide +kernel)).trans (by decide +kernel)

theorem s11 : state 11 = xs11.toFinset :=
  next_state s10 (letter_of_row r11) (by decide +kernel)

theorem r12 : row 11 = (12, 33, 20, 10, some ((0,0,2),(1,1,0)), (1,1,0)) :=
  (checked_row s11 (by decide +kernel)).trans (by decide +kernel)

theorem s12 : state 12 = xs12.toFinset :=
  next_state s11 (letter_of_row r12) (by decide +kernel)

theorem r13 : row 12 = (13, 28, 18, 9, some ((0,1,0),(1,1,1)), (0,2,0)) :=
  (checked_row s12 (by decide +kernel)).trans (by decide +kernel)

theorem s13 : state 13 = xs13.toFinset :=
  next_state s12 (letter_of_row r13) (by decide +kernel)

theorem r14 : row 13 = (14, 27, 14, 7, some ((0,1,0),(1,0,1)), (1,1,2)) :=
  (checked_row s13 (by decide +kernel)).trans (by decide +kernel)

theorem s14 : state 14 = xs14.toFinset :=
  next_state s13 (letter_of_row r14) (by decide +kernel)

theorem r15 : row 14 = (15, 23, 12, 6, some ((0,1,2),(1,1,1)), (2,0,2)) :=
  (checked_row s14 (by decide +kernel)).trans (by decide +kernel)

theorem s15 : state 15 = xs15.toFinset :=
  next_state s14 (letter_of_row r15) (by decide +kernel)

theorem r16 : row 15 = (16, 21, 10, 5, some ((1,1,1),(1,0,2)), (1,2,1)) :=
  (checked_row s15 (by decide +kernel)).trans (by decide +kernel)

theorem s16 : state 16 = xs16.toFinset :=
  next_state s15 (letter_of_row r16) (by decide +kernel)

theorem r17 : row 16 = (17, 19, 8, 4, some ((0,2,1),(1,2,1)), (1,1,2)) :=
  (checked_row s16 (by decide +kernel)).trans (by decide +kernel)

theorem s17 : state 17 = xs17.toFinset :=
  next_state s16 (letter_of_row r17) (by decide +kernel)

theorem r18 : row 17 = (18, 17, 6, 3, some ((0,0,1),(1,1,2)), (2,0,2)) :=
  (checked_row s17 (by decide +kernel)).trans (by decide +kernel)

theorem s18 : state 18 = xs18.toFinset :=
  next_state s17 (letter_of_row r18) (by decide +kernel)

theorem r19 : row 18 = (19, 14, 2, 1, some ((2,1,0),(1,1,2)), (1,0,2)) :=
  (checked_row s18 (by decide +kernel)).trans (by decide +kernel)

theorem s19 : state 19 = xs19.toFinset :=
  next_state s18 (letter_of_row r19) (by decide +kernel)

theorem r20 : row 19 = (20, 11, 0, 0, none, (0,0,0)) :=
  (checked_row s19 (by decide +kernel)).trans (by decide +kernel)

theorem s20 : state 20 = xs20.toFinset :=
  next_state s19 (letter_of_row r20) (by decide +kernel)

theorem r21 : row 20 = (21, 9, 0, 0, none, (0,0,0)) :=
  (checked_row s20 (by decide +kernel)).trans (by decide +kernel)

theorem s21 : state 21 = xs21.toFinset :=
  next_state s20 (letter_of_row r21) (by decide +kernel)

theorem r22 : row 21 = (22, 9, 0, 0, none, (0,0,0)) :=
  (checked_row s21 (by decide +kernel)).trans (by decide +kernel)

theorem s22 : state 22 = xs22.toFinset :=
  next_state s21 (letter_of_row r22) (by decide +kernel)

theorem r23 : row 22 = (23, 9, 0, 0, none, (0,0,0)) :=
  (checked_row s22 (by decide +kernel)).trans (by decide +kernel)

theorem s23 : state 23 = xs23.toFinset :=
  next_state s22 (letter_of_row r23) (by decide +kernel)

theorem r24 : row 23 = (24, 9, 0, 0, none, (0,0,0)) :=
  (checked_row s23 (by decide +kernel)).trans (by decide +kernel)

theorem s24 : state 24 = xs24.toFinset :=
  next_state s23 (letter_of_row r24) (by decide +kernel)

theorem r25 : row 24 = (25, 9, 0, 0, none, (0,0,0)) :=
  (checked_row s24 (by decide +kernel)).trans (by decide +kernel)

theorem s25 : state 25 = xs25.toFinset :=
  next_state s24 (letter_of_row r25) (by decide +kernel)

theorem r26 : row 25 = (26, 9, 0, 0, none, (0,0,0)) :=
  (checked_row s25 (by decide +kernel)).trans (by decide +kernel)

theorem s26 : state 26 = xs26.toFinset :=
  next_state s25 (letter_of_row r26) (by decide +kernel)

theorem r27 : row 26 = (27, 9, 0, 0, none, (0,0,0)) :=
  (checked_row s26 (by decide +kernel)).trans (by decide +kernel)

theorem s27 : state 27 = xs27.toFinset :=
  next_state s26 (letter_of_row r27) (by decide +kernel)

theorem r28 : row 27 = (28, 9, 0, 0, none, (0,0,0)) :=
  (checked_row s27 (by decide +kernel)).trans (by decide +kernel)

theorem s28 : state 28 = xs28.toFinset :=
  next_state s27 (letter_of_row r28) (by decide +kernel)

theorem r29 : row 28 = (29, 9, 0, 0, none, (0,0,0)) :=
  (checked_row s28 (by decide +kernel)).trans (by decide +kernel)

theorem s29 : state 29 = xs29.toFinset :=
  next_state s28 (letter_of_row r29) (by decide +kernel)

theorem r30 : row 29 = (30, 9, 0, 0, none, (0,0,0)) :=
  (checked_row s29 (by decide +kernel)).trans (by decide +kernel)

theorem s30 : state 30 = xs30.toFinset :=
  next_state s29 (letter_of_row r30) (by decide +kernel)

theorem r31 : row 30 = (31, 9, 0, 0, none, (0,0,0)) :=
  (checked_row s30 (by decide +kernel)).trans (by decide +kernel)

theorem s31 : state 31 = xs31.toFinset :=
  next_state s30 (letter_of_row r31) (by decide +kernel)

theorem r32 : row 31 = (32, 9, 0, 0, none, (0,0,0)) :=
  (checked_row s31 (by decide +kernel)).trans (by decide +kernel)

theorem s32 : state 32 = xs32.toFinset :=
  next_state s31 (letter_of_row r32) (by decide +kernel)

theorem r33 : row 32 = (33, 9, 0, 0, none, (0,0,0)) :=
  (checked_row s32 (by decide +kernel)).trans (by decide +kernel)

theorem s33 : state 33 = xs33.toFinset :=
  next_state s32 (letter_of_row r33) (by decide +kernel)

theorem r34 : row 33 = (34, 9, 0, 0, none, (0,0,0)) :=
  (checked_row s33 (by decide +kernel)).trans (by decide +kernel)

theorem s34 : state 34 = xs34.toFinset :=
  next_state s33 (letter_of_row r34) (by decide +kernel)

theorem r35 : row 34 = (35, 9, 0, 0, none, (0,0,0)) :=
  (checked_row s34 (by decide +kernel)).trans (by decide +kernel)

theorem s35 : state 35 = xs35.toFinset :=
  next_state s34 (letter_of_row r35) (by decide +kernel)

theorem r36 : row 35 = (36, 9, 0, 0, none, (0,0,0)) :=
  (checked_row s35 (by decide +kernel)).trans (by decide +kernel)

theorem s36 : state 36 = xs36.toFinset :=
  next_state s35 (letter_of_row r36) (by decide +kernel)

theorem r37 : row 36 = (37, 9, 0, 0, none, (0,0,0)) :=
  (checked_row s36 (by decide +kernel)).trans (by decide +kernel)

theorem s37 : state 37 = xs37.toFinset :=
  next_state s36 (letter_of_row r37) (by decide +kernel)

theorem r38 : row 37 = (38, 9, 0, 0, none, (0,0,0)) :=
  (checked_row s37 (by decide +kernel)).trans (by decide +kernel)

theorem s38 : state 38 = xs38.toFinset :=
  next_state s37 (letter_of_row r38) (by decide +kernel)

theorem r39 : row 38 = (39, 9, 0, 0, none, (0,0,0)) :=
  (checked_row s38 (by decide +kernel)).trans (by decide +kernel)

theorem s39 : state 39 = xs39.toFinset :=
  next_state s38 (letter_of_row r39) (by decide +kernel)


end Exact
