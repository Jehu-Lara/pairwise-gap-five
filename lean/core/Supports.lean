import Init
namespace Supports
set_option maxRecDepth 24000
set_option maxHeartbeats 300000000
-- Nested masks: bit s (0..31) refers to subset s of the five bits.
-- A numerical code 1+sum(16^(i+1)) records its affine column in base 16.
def col (s : Nat) := 1 + (if s.testBit 0 then 16 else 0) + (if s.testBit 1 then 256 else 0) + (if s.testBit 2 then 4096 else 0) + (if s.testBit 3 then 65536 else 0) + (if s.testBit 4 then 1048576 else 0)
def used (l : List Nat) := l.foldl (fun v s => v ||| (2^s)) 0
def relation (l r : List Nat) (m : Nat) : Bool :=
  (l.map col).sum == (r.map col).sum && (used l &&& used r) == 0 &&
  (used l ||| used r) == m && used l != 0 && l.length < 16 && r.length < 16
theorem circuits0 : (
  relation [6, 9, 17] [3, 5, 24] 16908904 &&
  relation [5, 10, 18] [3, 6, 24] 17040488 &&
  relation [3, 12, 20] [5, 6, 24] 17829992 &&
  relation [5, 10, 17] [3, 9, 20] 1181224 &&
  relation [3, 12, 17] [5, 9, 18] 397864 &&
  relation [5, 10] [3, 12] 5160 &&
  relation [3, 3, 28, 28] [5, 10, 22, 25] 306185256 &&
  relation [5, 5, 26, 26] [3, 12, 22, 25] 104861736 &&
  relation [3, 3, 28, 28] [5, 14, 18, 25] 302268456 &&
  relation [5, 5, 26, 26] [3, 14, 20, 25] 101728296) = true := by decide +kernel
#print axioms circuits0
theorem circuits10 : (
  relation [5, 18] [3, 20] 1310760 &&
  relation [5, 26] [3, 28] 335544360 &&
  relation [6, 9, 18] [3, 10, 20] 1312328 &&
  relation [6, 9] [3, 12] 4680 &&
  relation [3, 3, 28, 28] [6, 9, 21, 26] 337642056 &&
  relation [6, 10, 17] [3, 12, 18] 398408 &&
  relation [3, 12, 21, 26] [6, 6, 25, 25] 102764616 &&
  relation [3, 3, 28, 28] [6, 13, 17, 26] 335683656 &&
  relation [3, 13, 20, 26] [6, 6, 25, 25] 101720136 &&
  relation [6, 17] [3, 20] 1179720) = true := by decide +kernel
#print axioms circuits10
theorem circuits20 : (
  relation [6, 25] [3, 28] 301989960 &&
  relation [9, 10, 20] [3, 12, 24] 17831432 &&
  relation [3, 12, 21, 26] [9, 9, 22, 22] 73404936 &&
  relation [9, 14, 18, 21] [3, 3, 28, 28] 270811656 &&
  relation [9, 9, 22, 22] [3, 14, 21, 24] 23085576 &&
  relation [9, 18] [3, 24] 17039880 &&
  relation [9, 22] [3, 28] 272630280 &&
  relation [3, 12, 22, 25] [10, 10, 21, 21] 39851016 &&
  relation [10, 13, 17, 22] [3, 3, 28, 28] 272770056 &&
  relation [10, 10, 21, 21] [3, 13, 22, 24] 23077896) = true := by decide +kernel
#print axioms circuits20
theorem circuits30 : (
  relation [10, 17] [3, 24] 16909320 &&
  relation [10, 21] [3, 28] 270533640 &&
  relation [12, 17, 18] [3, 20, 24] 18223112 &&
  relation [14, 14, 17, 17] [3, 13, 20, 26] 68313096 &&
  relation [14, 14, 17, 17] [3, 13, 22, 24] 21127176 &&
  relation [13, 13, 18, 18] [3, 14, 20, 25] 34889736 &&
  relation [13, 13, 18, 18] [3, 14, 21, 24] 19161096 &&
  relation [13, 18] [3, 28] 268705800 &&
  relation [14, 17] [3, 28] 268582920 &&
  relation [6, 9] [5, 10] 1632) = true := by decide +kernel
#print axioms circuits30
theorem circuits40 : (
  relation [5, 12, 18] [6, 9, 20] 1315424 &&
  relation [6, 9, 19, 28] [5, 5, 26, 26] 336069216 &&
  relation [6, 12, 17] [5, 10, 20] 1184864 &&
  relation [5, 10, 19, 28] [6, 6, 25, 25] 302515296 &&
  relation [6, 11, 17, 28] [5, 5, 26, 26] 335677536 &&
  relation [5, 11, 18, 28] [6, 6, 25, 25] 302254176 &&
  relation [6, 17] [5, 18] 393312 &&
  relation [6, 25] [5, 26] 100663392 &&
  relation [9, 12, 18] [5, 10, 24] 17045024 &&
  relation [5, 10, 19, 28] [9, 9, 22, 22] 273155616) = true := by decide +kernel
#print axioms circuits40
theorem circuits50 : (
  relation [9, 14, 19, 20] [5, 5, 26, 26] 68698656 &&
  relation [9, 9, 22, 22] [5, 14, 19, 24] 21512736 &&
  relation [9, 20] [5, 24] 17826336 &&
  relation [9, 22] [5, 26] 71303712 &&
  relation [5, 10, 22, 25] [12, 12, 19, 19] 38278176 &&
  relation [10, 17, 20] [5, 18, 24] 18220064 &&
  relation [11, 12, 17, 22] [5, 5, 26, 26] 71440416 &&
  relation [12, 12, 19, 19] [5, 11, 22, 24] 21501984 &&
  relation [14, 14, 17, 17] [5, 11, 18, 28] 268847136 &&
  relation [14, 14, 17, 17] [5, 11, 22, 24] 21121056) = true := by decide +kernel
#print axioms circuits50
theorem circuits60 : (
  relation [5, 14, 18, 25] [11, 11, 20, 20] 34883616 &&
  relation [11, 11, 20, 20] [5, 14, 19, 24] 18368544 &&
  relation [5, 26] [11, 20] 68159520 &&
  relation [12, 17] [5, 24] 16912416 &&
  relation [5, 26] [12, 19] 67637280 &&
  relation [14, 17] [5, 26] 67256352 &&
  relation [10, 12, 17] [6, 9, 24] 16913984 &&
  relation [6, 9, 19, 28] [10, 10, 21, 21] 271058496 &&
  relation [6, 9, 21, 26] [12, 12, 19, 19] 69734976 &&
  relation [9, 18, 20] [6, 17, 24] 18219584) = true := by decide +kernel
#print axioms circuits60
theorem circuits70 : (
  relation [10, 13, 19, 20] [6, 6, 25, 25] 35136576 &&
  relation [10, 10, 21, 21] [6, 13, 19, 24] 19407936 &&
  relation [10, 20] [6, 24] 17826880 &&
  relation [10, 21] [6, 25] 35652672 &&
  relation [11, 12, 18, 21] [6, 6, 25, 25] 35919936 &&
  relation [12, 12, 19, 19] [6, 11, 21, 24] 19404864 &&
  relation [6, 11, 17, 28] [13, 13, 18, 18] 268838976 &&
  relation [6, 13, 17, 26] [11, 11, 20, 20] 68298816 &&
  relation [13, 13, 18, 18] [6, 11, 21, 24] 19146816 &&
  relation [11, 11, 20, 20] [6, 13, 19, 24] 18360384) = true := by decide +kernel
#print axioms circuits70
theorem circuits80 : (
  relation [11, 20] [6, 25] 34605120 &&
  relation [12, 18] [6, 24] 17043520 &&
  relation [12, 19] [6, 25] 34082880 &&
  relation [13, 18] [6, 25] 33824832 &&
  relation [9, 9, 22, 22] [7, 10, 17, 28] 272762496 &&
  relation [10, 10, 21, 21] [7, 9, 18, 28] 270796416 &&
  relation [9, 9, 22, 22] [7, 12, 17, 26] 71438976 &&
  relation [12, 12, 19, 19] [7, 9, 20, 26] 68686464 &&
  relation [14, 14, 17, 17] [7, 9, 18, 28] 268845696 &&
  relation [14, 14, 17, 17] [7, 9, 20, 26] 68305536) = true := by decide +kernel
#print axioms circuits80
theorem circuits90 : (
  relation [9, 14, 18, 21] [7, 7, 24, 24] 19153536 &&
  relation [9, 14, 19, 20] [7, 7, 24, 24] 18367104 &&
  relation [9, 22] [7, 24] 20972160 &&
  relation [10, 10, 21, 21] [7, 12, 18, 25] 35918976 &&
  relation [12, 12, 19, 19] [7, 10, 20, 25] 35132544 &&
  relation [13, 13, 18, 18] [7, 10, 17, 28] 268838016 &&
  relation [10, 13, 17, 22] [7, 7, 24, 24] 21111936 &&
  relation [13, 13, 18, 18] [7, 10, 20, 25] 34874496 &&
  relation [10, 13, 19, 20] [7, 7, 24, 24] 18359424 &&
  relation [10, 21] [7, 24] 18875520) = true := by decide +kernel
#print axioms circuits90
theorem circuits100 : (
  relation [11, 11, 20, 20] [7, 12, 17, 26] 68294784 &&
  relation [11, 12, 17, 22] [7, 7, 24, 24] 21108864 &&
  relation [11, 11, 20, 20] [7, 12, 18, 25] 34871424 &&
  relation [11, 12, 18, 21] [7, 7, 24, 24] 19142784 &&
  relation [13, 14, 19] [7, 11, 28] 268986496 &&
  relation [11, 14, 21] [7, 13, 26] 69232768 &&
  relation [11, 13, 22] [7, 14, 25] 37775488 &&
  relation [11, 21, 22] [7, 19, 28] 275253376 &&
  relation [7, 25, 26] [11, 19, 28] 369625216 &&
  relation [11, 20] [7, 24] 17827968) = true := by decide +kernel
#print axioms circuits100
theorem circuits110 : (
  relation [11, 21] [7, 25] 35653760 &&
  relation [11, 22] [7, 26] 71305344 &&
  relation [12, 19] [7, 24] 17305728 &&
  relation [13, 18] [7, 24] 17047680 &&
  relation [13, 19, 22] [7, 21, 26] 73932928 &&
  relation [13, 19] [7, 25] 34087040 &&
  relation [13, 21, 26] [7, 25, 28] 371204224 &&
  relation [13, 22] [7, 28] 272638080 &&
  relation [14, 17] [7, 24] 16924800 &&
  relation [14, 19, 21] [7, 22, 25] 40386688) = true := by decide +kernel
#print axioms circuits110
theorem circuits120 : (
  relation [14, 19] [7, 26] 67649664 &&
  relation [14, 21] [7, 28] 270549120 &&
  relation [14, 22, 25] [7, 26, 28] 373309568 &&
  relation [10, 17] [9, 18] 394752 &&
  relation [9, 22] [10, 21] 6292992 &&
  relation [12, 17] [9, 20] 1184256 &&
  relation [9, 22] [12, 19] 4723200 &&
  relation [14, 17] [9, 22] 4342272 &&
  relation [12, 18] [10, 20] 1315840 &&
  relation [12, 19] [10, 21] 2626560) = true := by decide +kernel
#print axioms circuits120
theorem circuits130 : (
  relation [13, 18] [10, 21] 2368512 &&
  relation [12, 19] [11, 20] 1579008 &&
  relation [13, 18] [11, 20] 1320960 &&
  relation [13, 19] [11, 21] 2631680 &&
  relation [11, 22, 25] [13, 19, 26] 105392128 &&
  relation [13, 22, 25] [11, 21, 28] 308291584 &&
  relation [13, 26] [11, 28] 335554560 &&
  relation [14, 17] [11, 20] 1198080 &&
  relation [14, 19, 25] [11, 21, 26] 103303168 &&
  relation [14, 19] [11, 22] 4737024) = true := by decide +kernel
#print axioms circuits130
theorem circuits140 : (
  relation [14, 21, 26] [11, 22, 28] 341854208 &&
  relation [14, 25] [11, 28] 302008320 &&
  relation [14, 17] [13, 18] 417792 &&
  relation [14, 21, 25] [13, 19, 28] 304635904 &&
  relation [13, 22, 26] [14, 19, 28] 340287488 &&
  relation [14, 21] [13, 22] 6316032 &&
  relation [14, 25] [13, 26] 100687872 &&
  relation [21, 26] [19, 28] 338165760 &&
  relation [22, 25] [19, 28] 306708480 &&
  relation [22, 25] [21, 26] 106954752) = true := by decide +kernel
#print axioms circuits140
def circuit (n : Nat) : Nat := (if n < 75 then (if n < 37 then (if n < 18 then (if n < 9 then (if n < 4 then (if n < 2 then (if n < 1 then 16908904 else 17040488) else (if n < 3 then 17829992 else 1181224)) else (if n < 6 then (if n < 5 then 397864 else 5160) else (if n < 7 then 306185256 else (if n < 8 then 104861736 else 302268456)))) else (if n < 13 then (if n < 11 then (if n < 10 then 101728296 else 1310760) else (if n < 12 then 335544360 else 1312328)) else (if n < 15 then (if n < 14 then 4680 else 337642056) else (if n < 16 then 398408 else (if n < 17 then 102764616 else 335683656))))) else (if n < 27 then (if n < 22 then (if n < 20 then (if n < 19 then 101720136 else 1179720) else (if n < 21 then 301989960 else 17831432)) else (if n < 24 then (if n < 23 then 73404936 else 270811656) else (if n < 25 then 23085576 else (if n < 26 then 17039880 else 272630280)))) else (if n < 32 then (if n < 29 then (if n < 28 then 39851016 else 272770056) else (if n < 30 then 23077896 else (if n < 31 then 16909320 else 270533640))) else (if n < 34 then (if n < 33 then 18223112 else 68313096) else (if n < 35 then 21127176 else (if n < 36 then 34889736 else 19161096)))))) else (if n < 56 then (if n < 46 then (if n < 41 then (if n < 39 then (if n < 38 then 268705800 else 268582920) else (if n < 40 then 1632 else 1315424)) else (if n < 43 then (if n < 42 then 336069216 else 1184864) else (if n < 44 then 302515296 else (if n < 45 then 335677536 else 302254176)))) else (if n < 51 then (if n < 48 then (if n < 47 then 393312 else 100663392) else (if n < 49 then 17045024 else (if n < 50 then 273155616 else 68698656))) else (if n < 53 then (if n < 52 then 21512736 else 17826336) else (if n < 54 then 71303712 else (if n < 55 then 38278176 else 18220064))))) else (if n < 65 then (if n < 60 then (if n < 58 then (if n < 57 then 71440416 else 21501984) else (if n < 59 then 268847136 else 21121056)) else (if n < 62 then (if n < 61 then 34883616 else 18368544) else (if n < 63 then 68159520 else (if n < 64 then 16912416 else 67637280)))) else (if n < 70 then (if n < 67 then (if n < 66 then 67256352 else 16913984) else (if n < 68 then 271058496 else (if n < 69 then 69734976 else 18219584))) else (if n < 72 then (if n < 71 then 35136576 else 19407936) else (if n < 73 then 17826880 else (if n < 74 then 35652672 else 35919936))))))) else (if n < 112 then (if n < 93 then (if n < 84 then (if n < 79 then (if n < 77 then (if n < 76 then 19404864 else 268838976) else (if n < 78 then 68298816 else 19146816)) else (if n < 81 then (if n < 80 then 18360384 else 34605120) else (if n < 82 then 17043520 else (if n < 83 then 34082880 else 33824832)))) else (if n < 88 then (if n < 86 then (if n < 85 then 272762496 else 270796416) else (if n < 87 then 71438976 else 68686464)) else (if n < 90 then (if n < 89 then 268845696 else 68305536) else (if n < 91 then 19153536 else (if n < 92 then 18367104 else 20972160))))) else (if n < 102 then (if n < 97 then (if n < 95 then (if n < 94 then 35918976 else 35132544) else (if n < 96 then 268838016 else 21111936)) else (if n < 99 then (if n < 98 then 34874496 else 18359424) else (if n < 100 then 18875520 else (if n < 101 then 68294784 else 21108864)))) else (if n < 107 then (if n < 104 then (if n < 103 then 34871424 else 19142784) else (if n < 105 then 268986496 else (if n < 106 then 69232768 else 37775488))) else (if n < 109 then (if n < 108 then 275253376 else 369625216) else (if n < 110 then 17827968 else (if n < 111 then 35653760 else 71305344)))))) else (if n < 131 then (if n < 121 then (if n < 116 then (if n < 114 then (if n < 113 then 17305728 else 17047680) else (if n < 115 then 73932928 else 34087040)) else (if n < 118 then (if n < 117 then 371204224 else 272638080) else (if n < 119 then 16924800 else (if n < 120 then 40386688 else 67649664)))) else (if n < 126 then (if n < 123 then (if n < 122 then 270549120 else 373309568) else (if n < 124 then 394752 else (if n < 125 then 6292992 else 1184256))) else (if n < 128 then (if n < 127 then 4723200 else 4342272) else (if n < 129 then 1315840 else (if n < 130 then 2626560 else 2368512))))) else (if n < 140 then (if n < 135 then (if n < 133 then (if n < 132 then 1579008 else 1320960) else (if n < 134 then 2631680 else 105392128)) else (if n < 137 then (if n < 136 then 308291584 else 335554560) else (if n < 138 then 1198080 else (if n < 139 then 103303168 else 4737024)))) else (if n < 145 then (if n < 142 then (if n < 141 then 341854208 else 302008320) else (if n < 143 then 417792 else (if n < 144 then 304635904 else 340287488))) else (if n < 147 then (if n < 146 then 6316032 else 100687872) else (if n < 148 then 338165760 else (if n < 149 then 306708480 else 106954752))))))))
def allow (n : Nat) : Nat := (if n < 16 then (if n < 8 then (if n < 4 then (if n < 2 then (if n < 1 then 1 else 1431655766) else (if n < 3 then 858993462 else 2004318072)) else (if n < 6 then (if n < 5 then 252645150 else 1600085868) else (if n < 7 then 1061109610 else 2139062144))) else (if n < 12 then (if n < 10 then (if n < 9 then 16712190 else 1442797308) else (if n < 11 then 872363770 else 2013231344)) else (if n < 14 then (if n < 13 then 268377838 else 1610575052) else (if n < 15 then 1073703594 else 2147450880)))) else (if n < 24 then (if n < 20 then (if n < 18 then (if n < 17 then 131070 else 1431764988) else (if n < 19 then 859242490 else 2004418544)) else (if n < 22 then (if n < 21 then 253689838 else 1600978892) else (if n < 23 then 1063976874 else 2139160320))) else (if n < 28 then (if n < 26 then (if n < 25 then 33488638 else 1459420412) else (if n < 27 then 922417914 else 2029056240)) else (if n < 30 then (if n < 29 then 518975214 else 1825361100) else (if n < 31 then 1789569706 else 2147483648)))))
def allowed (i j : Nat) : Bool := i == j || ((i &&& j) != i && (i &&& j) != j)
theorem comparable : ((List.range 32).all fun i => (List.range 32).all fun j => ((allow i).testBit j == allowed i j)) = true := by decide +kernel
def perm (n s : Nat) : Nat :=
  let key := (if n < 60 then (if n < 30 then (if n < 15 then (if n < 7 then (if n < 3 then (if n < 1 then 17043521 else (if n < 2 then 8917057 else 16916545)) else (if n < 5 then (if n < 4 then 4726849 else 8536129) else (if n < 6 then 4472897 else 17041537))) else (if n < 11 then (if n < 9 then (if n < 8 then 8915073 else 16851073) else (if n < 10 then 2629761 else 8470657)) else (if n < 13 then (if n < 12 then 2375809 else 16910593) else (if n < 14 then 4720897 else 16847105)))) else (if n < 22 then (if n < 18 then (if n < 16 then 2625793 else (if n < 17 then 4276481 else 2244865)) else (if n < 20 then (if n < 19 then 8522241 else 4459009) else (if n < 21 then 8458753 else 2363905))) else (if n < 26 then (if n < 24 then (if n < 23 then 4268545 else 2236929) else (if n < 25 then 17043490 else 8917026)) else (if n < 28 then (if n < 27 then 16916514 else 4726818) else (if n < 29 then 8536098 else 4472866))))) else (if n < 45 then (if n < 37 then (if n < 33 then (if n < 31 then 17040514 else (if n < 32 then 8914050 else 16818306)) else (if n < 35 then (if n < 34 then 1581186 else 8437890) else (if n < 36 then 1327234 else 16909570))) else (if n < 41 then (if n < 39 then (if n < 38 then 4719874 else 16814338) else (if n < 40 then 1577218 else 4243714)) else (if n < 43 then (if n < 42 then 1196290 else 8521218) else (if n < 44 then 4457986 else 8425986)))) else (if n < 52 then (if n < 48 then (if n < 46 then 1315330 else (if n < 47 then 4235778 else 1188354)) else (if n < 50 then (if n < 49 then 17041444 else 8914980) else (if n < 51 then 16850980 else 2629668))) else (if n < 56 then (if n < 54 then (if n < 53 then 8470564 else 2375716) else (if n < 55 then 17040452 else 8913988)) else (if n < 58 then (if n < 57 then 16818244 else 1581124) else (if n < 59 then 8437828 else 1327172)))))) else (if n < 90 then (if n < 75 then (if n < 67 then (if n < 63 then (if n < 61 then 16844036 else (if n < 62 then 2622724 else 16812292)) else (if n < 65 then (if n < 64 then 1575172 else 2146564) else (if n < 66 then 1130756 else 8455684))) else (if n < 71 then (if n < 69 then (if n < 68 then 2360836 else 8423940) else (if n < 70 then 1313284 else 2138628)) else (if n < 73 then (if n < 72 then 1122820 else 16910376) else (if n < 74 then 4720680 else 16846888)))) else (if n < 82 then (if n < 78 then (if n < 76 then 2625576 else (if n < 77 then 4276264 else 2244648)) else (if n < 80 then (if n < 79 then 16909384 else 4719688) else (if n < 81 then 16814152 else 1577032))) else (if n < 86 then (if n < 84 then (if n < 83 then 4243528 else 1196104) else (if n < 85 then 16843912 else 2622600)) else (if n < 88 then (if n < 87 then 16812168 else 1575048) else (if n < 89 then 2146440 else 1130632))))) else (if n < 105 then (if n < 97 then (if n < 93 then (if n < 91 then 4261384 else (if n < 92 then 2229768 else 4229640)) else (if n < 95 then (if n < 94 then 1182216 else 2134536) else (if n < 96 then 1118728 else 8521776))) else (if n < 101 then (if n < 99 then (if n < 98 then 4458544 else 8458288) else (if n < 100 then 2363440 else 4268080)) else (if n < 103 then (if n < 102 then 2236464 else 8520784) else (if n < 104 then 4457552 else 8425552)))) else (if n < 112 then (if n < 108 then (if n < 106 then 1314896 else (if n < 107 then 4235344 else 1187920)) else (if n < 110 then (if n < 109 then 8455312 else 2360464) else (if n < 111 then 8423568 else 1312912))) else (if n < 116 then (if n < 114 then (if n < 113 then 2138256 else 1122448) else (if n < 115 then 4261136 else 2229520)) else (if n < 118 then (if n < 117 then 4229392 else 1181968) else (if n < 119 then 2134288 else 1118480)))))))
  (if s.testBit 0 then ((key >>> 0) &&& 31) else 0) + (if s.testBit 1 then ((key >>> 5) &&& 31) else 0) + (if s.testBit 2 then ((key >>> 10) &&& 31) else 0) + (if s.testBit 3 then ((key >>> 15) &&& 31) else 0) + (if s.testBit 4 then ((key >>> 20) &&& 31) else 0)
def iso (n : Nat) :=
  let a := [perm n 1,perm n 2,perm n 4,perm n 8,perm n 16]
  a.all (fun i => [1,2,4,8,16].contains i) && a.eraseDups.length == 5
theorem relabel : ((List.range 120).all iso) = true := by decide +kernel
def basis (n : Nat) : List Nat := (if n < 15 then (if n < 7 then (if n < 3 then (if n < 1 then [0] else (if n < 2 then [1, 2, 4, 8, 16] else [1, 2, 4, 24])) else (if n < 5 then (if n < 4 then [1, 2, 12, 20, 24] else [1, 2, 28]) else (if n < 6 then [1, 6, 10, 12, 18] else [1, 6, 10, 18, 28]))) else (if n < 11 then (if n < 9 then (if n < 8 then [1, 6, 26, 28] else [1, 14, 22, 26, 28]) else (if n < 10 then [1, 30] else [3, 5, 6, 9, 17, 26])) else (if n < 13 then (if n < 12 then [3, 5, 6, 9, 18, 28] else [3, 5, 6, 9, 24]) else (if n < 14 then [3, 5, 9, 14, 18, 28] else [3, 5, 9, 17, 30])))) else (if n < 23 then (if n < 19 then (if n < 17 then (if n < 16 then [3, 5, 10, 20, 24] else [3, 5, 10, 22, 25]) else (if n < 18 then [3, 5, 14, 22, 25, 26] else [3, 5, 25, 30])) else (if n < 21 then (if n < 20 then [3, 12, 21, 22, 25] else [3, 13, 14, 21, 25, 28]) else (if n < 22 then [3, 13, 14, 21, 26, 28] else [3, 13, 21, 25, 30]))) else (if n < 27 then (if n < 25 then (if n < 24 then [3, 29, 30] else [7, 11, 13, 19, 28]) else (if n < 26 then [7, 11, 13, 19, 30] else [7, 11, 19, 29, 30])) else (if n < 29 then (if n < 28 then [7, 11, 21, 26, 28] else [7, 27, 29, 30]) else (if n < 30 then [15, 23, 27, 29, 30] else [31])))))
def image (a p : Nat) := (basis a).foldl (fun v s => v ||| (2 ^ (perm p s))) 0
inductive Tree where
  | hit (basis perm : Nat)
  | exclude (which : Nat)
  | branch (i u v w z : Nat) (no yes : Tree)
open Tree
def ok (t : Tree) (l h : Nat) : Bool :=
  match t with
  | hit a p => a < 31 && p < 120 && ((h &&& image a p) == h)
  | exclude c => c < 150 && ((l &&& circuit c) == circuit c)
  | branch i u v w z no yes =>
      i < 32 && u == l && v == (h &&& (4294967295 ^^^ (2^i))) &&
      w == (l ||| (2^i)) && z == (h &&& allow i) &&
      ok no u v && ok yes w z

-- Affine independence rules out the explicit balanced relations above.
def independentTest (s : Nat) : Prop :=
  ∀ c, c < 150 → s &&& circuit c ≠ circuit c
def antiTest (s : Nat) : Prop :=
  ∀ i, i < 32 → s.testBit i = true → s &&& allow i = s

def represented (s : Nat) : Prop :=
  ∃ a p, a < 31 ∧ p < 120 ∧ s &&& image a p = s

theorem sound (s : Nat) (rangeS : s &&& 4294967295 = s)
    (a : antiTest s) (c : independentTest s)
    (t : Tree) (l h : Nat) (lo : s &&& l = l) (hi : s &&& h = s)
    (H : ok t l h = true) : represented s := by
  induction t generalizing l h with
  | hit m p =>
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at H
    refine ⟨m,p,H.1.1,H.1.2,?_⟩
    calc
      _ = s &&& h &&& image m p := by rw [hi]
      _ = s := by rw [Nat.and_assoc,H.2,hi]
  | exclude j =>
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at H
    exfalso
    apply c j H.1
    calc
      _ = s &&& (l &&& circuit j) := by rw [H.2]
      _ = circuit j := by rw [← Nat.and_assoc,lo,H.2]
  | branch i u v w z no yes ih jh =>
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at H
    obtain ⟨⟨⟨⟨⟨⟨hi32, hu⟩,hv⟩,hw⟩,hz⟩,hn⟩,hy⟩ := H
    subst u v w z
    have H := And.intro (And.intro hi32 hn) hy
    by_cases bit : s.testBit i = true
    · apply jh _ _ _ _ H.2
      · apply Nat.eq_of_testBit_eq
        intro k
        have b := congrArg (fun n : Nat => n.testBit k) lo
        simp only [Nat.testBit_and] at b
        by_cases e : i = k
        · subst k
          simp [bit]
        · simp [e,b]
      · rw [← Nat.and_assoc,hi,a i H.1.1 bit]
    · apply ih _ _ lo _ H.1.2
      rw [← Nat.and_assoc,hi]
      apply Nat.eq_of_testBit_eq
      intro k
      have b := congrArg (fun n : Nat => n.testBit k) rangeS
      simp only [Nat.testBit_and] at b
      by_cases e : i=k
      · subst k
        simp [bit]
      · simp [e,b]

def tree : Tree :=
(branch 0 0 4294967294 1 1
(branch 31 0 2147483646 2147483648 2147483648
(branch 1 0 2147483644 2 1431655766
(branch 2 0 2147483640 4 858993460
(branch 4 0 2147483624 16 252645144
(branch 8 0 2147483368 256 16712168
(branch 16 0 2147417832 65536 130792
(branch 15 0 2147385064 32768 2147385344
(branch 23 0 2138996456 8388608 2139127296
(branch 27 0 2004778728 134217728 2020634848
(branch 29 0 1467907816 536870912 1682721992
(branch 30 0 394165992 1073741824 1110059688
(branch 3 0 394165984 8 393639528
(branch 13 0 394157792 8192 394161344
(branch 14 0 394141408 16384 394152608
(branch 20 0 393092832 1048576 119414496
(branch 25 0 359538400 33554432 376184032
(branch 26 0 292429536 67108864 342498016
(branch 7 0 292429408 128 292429440
(branch 19 0 291905120 524288 292036192
(branch 21 0 289807968 2097152 291774016
(branch 11 0 289805920 2048 289806432
(branch 22 0 285611616 4194304 289543712
(branch 28 0 17176160 268435456 268830304
(branch 5 0 17176128 32 17176160
(branch 6 0 17176064 64 17176128
(branch 9 0 17175552 512 17176064
(hit 11 93)
(branch 10 512 17175040 1536 17176064
(hit 11 91)
(branch 17 1536 17044992 132608 17176064
(hit 10 82)
(branch 18 132608 16913920 394752 17176064
(hit 10 76)
(exclude 123)))))
(branch 9 64 17175616 576 17176128
(branch 12 64 17171520 4160 17175616
(hit 11 47)
(branch 18 4160 16913472 266304 17175616
(hit 12 81)
(branch 24 266304 398400 17043520 17175616
(hit 12 33)
(exclude 81))))
(branch 10 576 17175104 1600 17176128
(branch 12 576 17171008 4672 17175104
(hit 12 100)
(branch 18 4672 16912960 266816 17175104
(hit 12 77)
(branch 24 266816 397888 17044032 17175104
(hit 15 17)
(exclude 81))))
(branch 12 1600 17172032 5696 17176128
(branch 17 1600 17040960 132672 17172032
(hit 11 41)
(branch 18 132672 16909888 394816 17172032
(hit 12 76)
(exclude 123)))
(branch 17 5696 17045056 136768 17176128
(branch 18 5696 16782912 267840 17045056
(hit 10 80)
(branch 24 267840 267840 17045056 17045056
(hit 11 39)
(exclude 81)))
(branch 18 136768 16913984 398912 17176128
(branch 24 136768 136768 16913984 16913984
(hit 12 80)
(exclude 66))
(exclude 123)))))))
(branch 6 32 17176096 96 17176160
(branch 9 32 17175584 544 17176096
(branch 12 32 17171488 4128 17175584
(hit 12 106)
(branch 17 4128 17044512 135200 17175584
(hit 12 83)
(branch 24 135200 398368 16912416 17175584
(hit 15 11)
(exclude 63))))
(branch 10 544 17175072 1568 17176096
(branch 12 544 17170976 4640 17175072
(hit 11 23)
(branch 17 4640 17044000 135712 17175072
(hit 12 75)
(branch 24 135712 397856 16912928 17175072
(hit 12 9)
(exclude 63))))
(branch 12 1568 17172000 5664 17176096
(branch 17 1568 17040928 132640 17172000
(hit 12 82)
(branch 18 132640 16909856 394784 17172000
(hit 11 17)
(exclude 123)))
(branch 17 5664 17045024 136736 17176096
(branch 18 5664 16782880 267808 17045024
(hit 10 74)
(branch 24 267808 267808 17045024 17045024
(hit 12 74)
(exclude 48)))
(branch 18 136736 16913952 398880 17176096
(branch 24 136736 136736 16913952 16913952
(hit 11 15)
(exclude 63))
(exclude 123))))))
(branch 9 96 17175648 608 17176160
(branch 12 96 17171552 4192 17175648
(branch 17 96 17040480 131168 17171552
(hit 12 41)
(branch 18 131168 16909408 393312 17171552
(hit 15 10)
(exclude 46)))
(branch 17 4192 17044576 135264 17175648
(branch 18 4192 16782432 266336 17044576
(hit 11 62)
(branch 24 266336 267360 17043552 17044576
(hit 11 33)
(exclude 81)))
(branch 18 135264 16913504 397408 17175648
(branch 24 135264 136288 16912480 16913504
(hit 12 56)
(exclude 63))
(exclude 46))))
(branch 10 608 17175136 1632 17176160
(branch 12 608 17171040 4704 17175136
(branch 17 608 17039968 131680 17171040
(hit 15 8)
(branch 18 131680 16908896 393824 17171040
(hit 12 17)
(exclude 46)))
(branch 17 4704 17044064 135776 17175136
(branch 18 4704 16781920 266848 17044064
(hit 11 60)
(branch 24 266848 266848 17044064 17044064
(hit 12 50)
(exclude 81)))
(branch 18 135776 16912992 397920 17175136
(branch 24 135776 135776 16912992 16912992
(hit 11 9)
(exclude 63))
(exclude 46))))
(exclude 39)))))
(branch 5 268435456 268830272 268435488 268830304
(branch 9 268435456 268829760 268435968 268830272
(hit 10 42)
(branch 10 268435968 268829248 268436992 268830272
(hit 11 5)
(branch 17 268436992 268699200 268568064 268830272
(hit 10 36)
(branch 18 268568064 268568128 268830208 268830272
(hit 11 3)
(exclude 123)))))
(branch 6 268435488 268830240 268435552 268830304
(branch 9 268435488 268829728 268436000 268830240
(hit 11 4)
(branch 10 268436000 268829216 268437024 268830240
(hit 10 18)
(branch 17 268437024 268699168 268568096 268830240
(hit 11 2)
(branch 18 268568096 268568096 268830240 268830240
(hit 10 12)
(exclude 123)))))
(branch 9 268435552 268829792 268436064 268830304
(branch 17 268435552 268698720 268566624 268829792
(hit 10 30)
(branch 18 268566624 268567648 268828768 268829792
(hit 11 1)
(exclude 46)))
(branch 10 268436064 268829280 268437088 268830304
(branch 17 268436064 268698208 268567136 268829280
(hit 11 0)
(branch 18 268567136 268567136 268829280 268829280
(hit 10 6)
(exclude 46)))
(exclude 39))))))
(branch 28 4194304 21108256 272629760 272762400
(branch 5 4194304 21108224 4194336 21108256
(hit 10 90)
(branch 12 4194336 21104160 4198432 21108256
(hit 11 17)
(branch 17 4198432 20977184 4329504 21108256
(hit 10 84)
(branch 24 4329504 4331040 21106720 21108256
(hit 11 15)
(exclude 63)))))
(hit 13 15)))
(branch 22 2048 285612128 4196352 289544224
(branch 28 2048 17176672 268437504 268830816
(branch 5 2048 17176640 2080 17176672
(branch 6 2048 17176576 2112 17176640
(hit 10 118)
(branch 12 2112 17172544 6208 17176640
(hit 10 104)
(branch 18 6208 16914496 268352 17176640
(hit 11 71)
(branch 24 268352 399424 17045568 17176640
(hit 11 69)
(exclude 81)))))
(branch 6 2080 17176608 2144 17176672
(branch 12 2080 17172512 6176 17176608
(hit 10 98)
(branch 17 6176 17045536 137248 17176608
(hit 11 70)
(branch 24 137248 399392 16914464 17176608
(hit 11 67)
(exclude 63))))
(branch 12 2144 17172576 6240 17176672
(branch 17 2144 17041504 133216 17172576
(hit 11 68)
(branch 18 133216 16910432 395360 17172576
(hit 11 66)
(exclude 46)))
(branch 17 6240 17045600 137312 17176672
(branch 18 6240 16783456 268384 17045600
(hit 10 64)
(branch 24 268384 268384 17045600 17045600
(hit 10 58)
(exclude 81)))
(branch 18 137312 16914528 399456 17176672
(branch 24 137312 137312 16914528 16914528
(hit 10 52)
(exclude 63))
(exclude 46))))))
(branch 5 268437504 268830784 268437536 268830816
(hit 16 44)
(branch 6 268437536 268830752 268437600 268830816
(hit 16 20)
(branch 17 268437600 268699744 268568672 268830816
(hit 16 34)
(branch 18 268568672 268568672 268830816 268830816
(hit 16 10)
(exclude 46))))))
(branch 28 4196352 21108768 272631808 272762912
(branch 5 4196352 21108736 4196384 21108768
(hit 16 94)
(branch 12 4196384 21104672 4200480 21108768
(hit 16 21)
(branch 17 4200480 20977696 4331552 21108768
(hit 16 61)
(branch 24 4331552 4331552 21108768 21108768
(hit 16 11)
(exclude 63)))))
(hit 17 10))))
(branch 22 2097152 287579712 6291456 291511808
(branch 11 2097152 287577664 2099200 287578176
(branch 28 2097152 19142208 270532608 270796352
(branch 6 2097152 19142144 2097216 19142208
(hit 10 92)
(branch 12 2097216 19138112 2101312 19142208
(hit 11 41)
(branch 18 2101312 18880064 2363456 19142208
(hit 10 86)
(branch 24 2363456 2364992 19140672 19142208
(hit 11 39)
(exclude 81)))))
(hit 13 39))
(branch 28 2099200 19142720 270534656 270796864
(branch 6 2099200 19142656 2099264 19142720
(hit 16 95)
(branch 12 2099264 19138624 2103360 19142720
(hit 16 45)
(branch 18 2103360 18880576 2365504 19142720
(hit 16 63)
(branch 24 2365504 2365504 19142720 19142720
(hit 16 35)
(exclude 81)))))
(hit 17 34)))
(branch 11 6291456 291509760 6293504 291510272
(branch 28 6291456 23074304 274726912 274728448
(branch 9 6291456 23073792 6291968 23074304
(hit 13 81)
(branch 10 6291968 23073280 6292992 23074304
(hit 13 75)
(exclude 124)))
(branch 9 274726912 274727936 274727424 274728448
(hit 20 39)
(branch 10 274727424 274727424 274728448 274728448
(hit 20 15)
(exclude 124))))
(branch 28 6293504 23074816 274728960 274728960
(hit 17 88)
(hit 24 66)))))
(branch 11 524288 292034144 526336 292034656
(branch 28 524288 23598688 268959744 275252832
(branch 21 524288 21501536 2621440 23598656
(branch 6 524288 21501472 524352 17307232
(branch 9 524288 21500960 524800 21501472
(hit 13 87)
(branch 12 524800 21497376 528896 21501472
(hit 13 73)
(branch 22 528896 17307168 4723200 21501472
(hit 10 74)
(exclude 126))))
(branch 5 524352 17307200 524384 17307232
(hit 10 80)
(branch 9 524384 17306720 524896 17307232
(hit 11 62)
(branch 10 524896 17306208 525920 17307232
(hit 11 60)
(exclude 39)))))
(branch 22 2621440 19404352 6815744 23598592
(branch 10 2621440 19403328 2622464 19404352
(hit 13 85)
(branch 12 2622464 19400256 2626560 19404352
(hit 13 79)
(exclude 129)))
(branch 9 6815744 23598080 6816256 23598592
(branch 10 6815744 23597056 6816768 23598080
(hit 17 94)
(branch 12 6816768 23593984 6820864 23598080
(hit 17 92)
(exclude 129)))
(branch 10 6816256 23597568 6817280 23598592
(branch 12 6816256 23593472 6820352 23597568
(hit 17 90)
(exclude 126))
(exclude 124)))))
(branch 5 268959744 275252800 268959776 273155680
(branch 6 268959744 275252736 268959808 271058496
(branch 9 268959744 275252224 268960256 275252736
(hit 20 39)
(branch 10 268960256 275251712 268961280 275252736
(hit 20 15)
(branch 21 268961280 273155584 271058432 275252736
(hit 17 78)
(branch 22 271058432 271058432 275252736 275252736
(hit 17 72)
(exclude 124)))))
(branch 9 268959808 271057984 268960320 271058496
(hit 17 32)
(branch 10 268960320 271057472 268961344 271058496
(hit 19 14)
(branch 21 268961344 268961344 271058496 271058496
(hit 16 38)
(exclude 67)))))
(branch 6 268959776 273155616 268959840 268961376
(branch 9 268959776 273155104 268960288 273155616
(hit 19 38)
(branch 10 268960288 273154592 268961312 273155616
(hit 17 8)
(branch 22 268961312 268961312 273155616 273155616
(hit 16 14)
(exclude 49))))
(branch 9 268959840 268960864 268960352 268961376
(hit 16 32)
(branch 10 268960352 268960352 268961376 268961376
(hit 16 8)
(exclude 39))))))
(branch 28 526336 23599200 268961792 275253344
(branch 5 526336 23599168 526368 21502048
(branch 6 526336 23599104 526400 19404864
(hit 17 94)
(branch 12 526400 19400768 530496 19404864
(hit 19 35)
(branch 21 530496 17307712 2627648 19404864
(hit 13 60)
(branch 24 2627648 2627648 19404864 19404864
(hit 17 56)
(exclude 75)))))
(branch 22 526368 17307744 4720672 21501984
(hit 13 60)
(branch 12 4720672 21497888 4724768 21501984
(hit 19 11)
(branch 24 4724768 4724768 21501984 21501984
(hit 17 50)
(exclude 57)))))
(branch 5 268961792 275253312 268961824 273156192
(branch 6 268961792 275253248 268961856 271059008
(hit 24 108)
(hit 21 31))
(branch 6 268961824 273156128 268961888 268961888
(hit 21 7)
(hit 17 48))))))
(branch 19 128 291905152 524416 292036224
(branch 11 128 291903104 2176 291903616
(branch 28 128 23467648 268435584 275121792
(branch 21 128 21370496 2097280 23336576
(branch 18 128 21108352 262272 17176192
(branch 9 128 21107840 640 21108352
(hit 13 93)
(branch 22 640 16914048 4194944 21108352
(hit 10 76)
(branch 24 4194944 4331136 20972160 21108352
(hit 13 72)
(exclude 92))))
(branch 9 262272 17175680 262784 17176192
(hit 11 93)
(branch 10 262784 17175168 263808 17176192
(hit 11 91)
(branch 17 263808 17045120 394880 17176192
(hit 10 82)
(exclude 123)))))
(branch 22 2097280 19142272 6291584 23074432
(branch 10 2097280 19141248 2098304 19142272
(hit 13 91)
(branch 24 2098304 2365056 18875520 19142272
(hit 13 78)
(exclude 99)))
(branch 9 6291584 23073920 6292096 23074432
(branch 10 6291584 23072896 6292608 23073920
(hit 17 88)
(branch 24 6292608 6296704 23069824 23073920
(hit 17 86)
(exclude 99)))
(branch 10 6292096 23073408 6293120 23074432
(branch 24 6292096 6296192 23069312 23073408
(hit 17 84)
(exclude 92))
(exclude 124)))))
(branch 17 268435584 274990720 268566656 273024640
(branch 18 268435584 274728576 268697728 270796416
(branch 9 268435584 274728064 268436096 274728576
(hit 20 39)
(branch 10 268436096 274727552 268437120 274728576
(hit 20 15)
(branch 21 268437120 272631424 270534272 274728576
(hit 17 78)
(branch 22 270534272 270534272 274728576 274728576
(hit 17 72)
(exclude 124)))))
(branch 9 268697728 270795904 268698240 270796416
(hit 17 46)
(branch 10 268698240 270795392 268699264 270796416
(hit 19 16)
(branch 21 268699264 268699264 270796416 270796416
(hit 16 40)
(exclude 85)))))
(branch 18 268566656 272762496 268828800 268830336
(branch 9 268566656 272761984 268567168 272762496
(hit 19 40)
(branch 10 268567168 272761472 268568192 272762496
(hit 17 22)
(branch 22 268568192 268568192 272762496 272762496
(hit 16 16)
(exclude 84))))
(branch 9 268828800 268829824 268829312 268830336
(hit 16 46)
(branch 10 268829312 268829312 268830336 268830336
(hit 16 22)
(exclude 123))))))
(branch 28 2176 23468160 268437632 275122304
(branch 17 2176 23337088 133248 21371008
(branch 18 2176 23074944 264320 19142784
(hit 17 88)
(branch 12 264320 19138688 268416 19142784
(hit 17 106)
(branch 21 268416 17045632 2365568 19142784
(hit 13 114)
(branch 24 2365568 2365568 19142784 19142784
(hit 19 45)
(exclude 103)))))
(branch 22 133248 17176704 4327552 21108864
(hit 13 114)
(branch 12 4327552 21104768 4331648 21108864
(hit 17 100)
(branch 24 4331648 4331648 21108864 21108864
(hit 19 21)
(exclude 101)))))
(branch 17 268437632 274991232 268568704 273025152
(branch 18 268437632 274729088 268699776 270796928
(hit 24 66)
(hit 21 42))
(branch 18 268568704 272763008 268830848 268830848
(hit 21 18)
(hit 17 96)))))
(branch 11 524416 292034176 526464 292034688
(branch 28 524416 23598720 268959872 275252864
(branch 9 524416 23598208 524928 23598720
(branch 10 524416 23597184 525440 23598208
(branch 12 524416 23593088 528512 23597184
(hit 20 114)
(branch 24 528512 6819968 17305728 23597184
(hit 20 60)
(exclude 112)))
(branch 12 525440 23594112 529536 23598208
(branch 21 525440 21496960 2622592 23594112
(hit 17 82)
(branch 24 2622592 6816896 19399808 23594112
(hit 20 36)
(exclude 99)))
(branch 21 529536 21501056 2626688 23598208
(branch 24 529536 4723840 17306752 21501056
(hit 17 80)
(exclude 112))
(exclude 129))))
(branch 10 524928 23597696 525952 23598720
(branch 12 524928 23593600 529024 23597696
(branch 22 524928 19399296 4719232 23593600
(hit 17 76)
(branch 24 4719232 6816384 21496448 23593600
(hit 20 12)
(exclude 92)))
(branch 22 529024 19403392 4723328 23597696
(branch 24 529024 2626176 17306240 19403392
(hit 17 74)
(exclude 112))
(exclude 126)))
(branch 12 525952 23594624 530048 23598720
(branch 21 525952 21497472 2623104 23594624
(branch 22 525952 17303168 4720256 21497472
(hit 13 90)
(branch 24 4720256 4720256 21497472 21497472
(hit 17 78)
(exclude 92)))
(branch 22 2623104 19400320 6817408 23594624
(branch 24 2623104 2623104 19400320 19400320
(hit 17 72)
(exclude 99))
(exclude 124)))
(branch 21 530048 21501568 2627200 23598720
(branch 22 530048 17307264 4724352 21501568
(branch 24 530048 530048 17307264 17307264
(hit 13 84)
(exclude 112))
(exclude 126))
(exclude 129)))))
(branch 9 268959872 275252352 268960384 275252864
(hit 20 39)
(branch 10 268960384 275251840 268961408 275252864
(hit 20 15)
(branch 21 268961408 273155712 271058560 275252864
(hit 17 78)
(branch 22 271058560 271058560 275252864 275252864
(hit 17 72)
(exclude 124))))))
(branch 28 526464 23599232 268961920 275253376
(branch 12 526464 23595136 530560 23599232
(hit 20 114)
(branch 24 530560 6822016 17307776 23599232
(hit 20 60)
(exclude 112)))
(branch 21 268961920 273156224 271059072 275253376
(hit 24 25)
(branch 22 271059072 271059072 275253376 275253376
(hit 24 1)
(exclude 107)))))))
(branch 5 67108864 342497984 67108896 340400736
(branch 6 67108864 342497920 67108928 338303552
(branch 17 67108864 342366848 67239936 339876480
(branch 11 67108864 342364800 67110912 342366336
(branch 12 67108864 342360704 67112960 73929344
(branch 19 67108864 341836416 67633152 342360704
(hit 21 15)
(branch 21 67633152 340263552 69730304 342360704
(hit 21 13)
(branch 28 69730304 73925248 338165760 342360704
(hit 20 13)
(exclude 147))))
(branch 9 67112960 73928832 67113472 73929344
(hit 20 63)
(branch 19 67113472 73405056 67637760 73929344
(hit 17 84)
(branch 22 67637760 69735040 71832064 73929344
(hit 17 74)
(exclude 126)))))
(branch 28 67110912 73930880 335546368 342362240
(branch 7 67110912 73930752 67111040 73930880
(hit 21 65)
(branch 22 67111040 69736576 71305344 73930880
(hit 21 60)
(exclude 111)))
(branch 7 335546368 342362112 335546496 342362240
(branch 19 335546368 341837824 336070656 342362112
(hit 24 111)
(branch 21 336070656 340264960 338167808 342362112
(hit 21 7)
(exclude 147)))
(branch 19 335546496 341837952 336070784 342362240
(branch 22 335546496 337643648 339740800 341837952
(hit 27 0)
(exclude 111))
(branch 21 336070784 340265088 338167936 342362240
(branch 22 336070784 336070784 340265088 340265088
(hit 24 27)
(exclude 111))
(exclude 147))))))
(branch 9 67239936 339875968 67240448 339874432
(branch 12 67239936 339871872 67244032 71440512
(branch 7 67239936 339871744 67240064 339871872
(hit 17 20)
(branch 11 67240064 339869824 67242112 339871872
(hit 17 22)
(branch 22 67242112 335677568 71436416 339871872
(hit 21 19)
(exclude 111))))
(branch 7 67244032 71440384 67244160 71440512
(hit 19 88)
(branch 11 67244160 71438464 67246208 71440512
(hit 19 64)
(branch 22 67246208 67246208 71440512 71440512
(hit 19 23)
(exclude 111)))))
(branch 12 67240448 339870336 67244544 71438976
(hit 17 22)
(branch 7 67244544 71438848 67244672 71438976
(hit 13 13)
(branch 22 67244672 67244672 71438976 71438976
(hit 16 17)
(exclude 86))))))
(branch 17 67108928 338172480 67240000 335682112
(branch 9 67108928 338171968 67109440 338170432
(branch 28 67108928 69736512 335544384 338167872
(hit 17 56)
(branch 19 335544384 337643584 336068672 338167872
(hit 21 33)
(branch 21 336068672 336070720 338165824 338167872
(hit 17 54)
(exclude 147))))
(branch 12 67109440 338166336 67113536 69734976
(branch 19 67109440 337642048 67633728 338166336
(hit 19 56)
(branch 21 67633728 336069184 69730880 338166336
(hit 19 32)
(branch 28 69730880 69730880 338166336 338166336
(hit 19 12)
(exclude 147))))
(branch 19 67113536 69210688 67637824 69734976
(hit 16 62)
(branch 21 67637824 67637824 69734976 69734976
(hit 13 63)
(exclude 68)))))
(branch 9 67240000 335681600 67240512 335680064
(branch 12 67240000 335677504 67244096 67246144
(hit 19 34)
(hit 13 48))
(branch 12 67240512 335675968 67244608 67244608
(hit 13 3)
(hit 11 9)))))
(branch 9 67108896 340400224 67109408 340398688
(branch 12 67108896 340396128 67112992 71964768
(branch 6 67108896 340396064 67108960 336201824
(branch 17 67108896 340264992 67239968 339871776
(hit 21 7)
(hit 17 20))
(branch 17 67108960 336070752 67240032 335677536
(hit 17 54)
(branch 11 67240032 335675488 67242080 335677536
(hit 13 9)
(branch 28 67242080 67242080 335677536 335677536
(hit 13 48)
(exclude 44)))))
(branch 17 67112992 71833696 67244064 71440480
(branch 6 67112992 71833632 67113056 67639392
(branch 19 67112992 71309344 67637280 71833632
(hit 17 60)
(exclude 64))
(branch 19 67113056 67115104 67637344 67639392
(hit 13 48)
(exclude 64)))
(branch 22 67244064 67246176 71438368 71440416
(hit 13 48)
(branch 11 71438368 71438368 71440416 71440416
(hit 13 7)
(exclude 56)))))
(branch 19 67109408 339874400 67633696 340267616
(branch 22 67109408 335680096 71303712 339874336
(branch 12 67109408 335676000 67113504 67244640
(hit 13 9)
(hit 11 9))
(exclude 53))
(branch 12 67633696 340263520 67637792 71832160
(branch 6 67633696 340263456 67633760 336069216
(branch 22 67633696 336069152 71828000 340263456
(hit 17 14)
(exclude 53))
(branch 28 67633760 67633760 336069216 336069216
(hit 13 49)
(exclude 41)))
(exclude 64))))))
(branch 18 33554432 375921888 33816576 304356576
(branch 5 33554432 375921856 33554464 373824608
(branch 6 33554432 375921792 33554496 371727424
(branch 10 33554432 375920768 33555456 308810880
(branch 28 33554432 107485312 301989888 375916672
(branch 7 33554432 107485184 33554560 107485312
(branch 21 33554432 105388032 35651584 107485184
(hit 20 87)
(branch 22 35651584 103290880 39845888 107485184
(hit 20 85)
(branch 26 39845888 40376320 106954752 107485184
(hit 21 64)
(exclude 149))))
(branch 11 33554560 107483264 33556608 107485312
(branch 21 33554560 105386112 35651712 107483264
(hit 21 63)
(branch 22 35651712 103288960 39846016 107483264
(hit 21 61)
(branch 26 39846016 40374400 106954880 107483264
(hit 20 61)
(exclude 149))))
(branch 21 33556608 105388160 35653760 107485312
(branch 22 33556608 101193856 37750912 105388160
(hit 20 84)
(branch 26 37750912 38279296 104859776 105388160
(hit 21 62)
(exclude 111)))
(exclude 110))))
(branch 7 301989888 375916544 301990016 375916672
(branch 19 301989888 375392256 302514176 375916544
(branch 21 301989888 373295104 304087040 375392256
(hit 21 9)
(branch 22 304087040 371197952 308281344 375392256
(hit 21 33)
(branch 26 308281344 308283392 375390208 375392256
(hit 24 109)
(exclude 149))))
(branch 21 302514176 373819392 304611328 375916544
(branch 22 302514176 369625088 306708480 373819392
(hit 20 9)
(exclude 148))
(branch 22 304611328 371722240 308805632 375916544
(branch 26 304611328 304613376 371720192 371722240
(hit 21 31)
(exclude 147))
(exclude 148))))
(branch 11 301990016 375914624 301992064 375916672
(branch 19 301990016 375390336 302514304 375914624
(branch 21 301990016 373293184 304087168 375390336
(hit 24 117)
(branch 22 304087168 371196032 308281472 375390336
(hit 24 115)
(branch 26 308281472 308281472 375390336 375390336
(hit 21 39)
(exclude 149))))
(branch 21 302514304 373817472 304611456 375914624
(branch 22 302514304 369623168 306708608 373817472
(hit 24 114)
(exclude 148))
(branch 22 304611456 371720320 308805760 375914624
(branch 26 304611456 304611456 371720320 371720320
(hit 21 37)
(exclude 147))
(exclude 148))))
(branch 19 301992064 375392384 302516352 375916672
(branch 21 301992064 373295232 304089216 375392384
(branch 22 301992064 369100928 306186368 373295232
(hit 24 90)
(branch 26 306186368 306186368 373295232 373295232
(hit 27 2)
(exclude 111)))
(exclude 110))
(branch 21 302516352 373819520 304613504 375916672
(branch 22 302516352 369625216 306710656 373819520
(branch 26 302516352 302516352 369625216 369625216
(hit 24 3)
(exclude 108))
(exclude 148))
(exclude 110))))))
(branch 12 33555456 308806784 33559552 40375424
(branch 19 33555456 308282496 34079744 308806784
(hit 21 39)
(branch 22 34079744 304612480 38274048 308806784
(hit 21 37)
(branch 28 38274048 40371328 306709504 308806784
(hit 20 37)
(exclude 148))))
(branch 19 33559552 39851136 34083840 40375424
(hit 17 86)
(branch 21 34083840 38278272 36180992 40375424
(hit 17 80)
(exclude 129)))))
(branch 10 33554496 371726400 33555520 304616512
(branch 12 33554496 371722304 33558592 103290944
(branch 19 33554496 371198016 34078784 371722304
(hit 21 33)
(branch 21 34078784 369625152 36175936 371722304
(hit 20 33)
(branch 26 36175936 304613440 103284800 371722304
(hit 21 31)
(branch 28 103284800 103286848 371720256 371722304
(hit 20 31)
(exclude 147)))))
(branch 19 33558592 102766656 34082880 103290944
(hit 17 62)
(exclude 82)))
(branch 12 33555520 304612416 33559616 36181056
(branch 21 33555520 302515264 35652672 304612416
(hit 17 38)
(exclude 73))
(branch 19 33559616 35656768 34083904 36181056
(branch 21 33559616 33559616 35656768 35656768
(hit 10 38)
(exclude 73))
(exclude 82)))))
(branch 10 33554464 373823584 33555488 306713696
(branch 6 33554464 373823520 33554528 369629280
(branch 12 33554464 373819424 33558560 105388064
(branch 19 33554464 373295136 34078752 373819424
(hit 21 9)
(branch 22 34078752 369625120 38273056 373819424
(hit 20 9)
(branch 28 38273056 105383968 306708512 373819424
(hit 20 7)
(exclude 148))))
(branch 19 33558560 104863776 34082848 105388064
(hit 17 60)
(branch 26 34082848 38279200 101191712 105388064
(hit 17 50)
(exclude 64))))
(branch 12 33554528 369625184 33558624 101193824
(branch 26 33554528 302516320 100663392 369625184
(hit 17 48)
(exclude 47))
(branch 19 33558624 100669536 34082912 101193824
(branch 26 33558624 33560672 100667488 100669536
(hit 13 54)
(exclude 47))
(exclude 82))))
(branch 6 33555488 306713632 33555552 302519392
(branch 12 33555488 306709536 33559584 38278176
(branch 19 33555488 306185248 34079776 306709536
(hit 19 50)
(branch 22 34079776 302515232 38274080 306709536
(hit 19 8)
(branch 28 38274080 38274080 306709536 306709536
(hit 19 6)
(exclude 148))))
(branch 19 33559584 37753888 34083872 38278176
(hit 16 60)
(branch 22 34083872 34083872 38278176 38278176
(hit 13 61)
(exclude 54))))
(branch 12 33555552 302515296 33559648 34083936
(branch 19 33555552 301991008 34079840 302515296
(hit 13 33)
(branch 28 34079840 34079840 302515296 302515296
(hit 13 55)
(exclude 43)))
(branch 19 33559648 33559648 34083936 34083936
(hit 10 62)
(exclude 82))))))
(branch 7 33816576 304356448 33816704 304356480
(branch 11 33816576 304354400 33818624 304355424
(branch 21 33816576 302257248 35913728 304354368
(branch 12 33816576 302253152 33820672 33821792
(hit 13 33)
(hit 11 33))
(branch 12 35913728 304350272 35917824 35918912
(branch 6 35913728 304350208 35913792 304350272
(hit 17 46)
(branch 10 35913792 304349248 35914816 304350272
(hit 17 44)
(exclude 73)))
(branch 6 35917824 35918848 35917888 35918912
(hit 13 37)
(branch 10 35917888 35917888 35918912 35918912
(hit 13 31)
(exclude 73)))))
(branch 5 33818624 304355392 33818656 302258272
(branch 12 33818624 304351296 33822720 35919936
(hit 17 44)
(branch 6 33822720 35919872 33822784 35919936
(hit 19 89)
(branch 21 33822784 33822784 35919936 35919936
(hit 13 54)
(exclude 74))))
(branch 28 33818656 33822816 302254112 302254176
(hit 13 54)
(branch 6 302254112 302254112 302254176 302254176
(hit 19 10)
(exclude 45)))))
(branch 10 33816704 304355456 33817728 304354432
(branch 12 33816704 304351360 33820800 35920000
(branch 11 33816704 304349312 33818752 304351360
(hit 17 46)
(branch 21 33818752 302254208 35915904 304351360
(hit 21 43)
(exclude 110)))
(branch 11 33820800 35917952 33822848 35920000
(hit 19 65)
(branch 21 33822848 33822848 35920000 35920000
(hit 19 47)
(exclude 110))))
(branch 12 33817728 304350336 33821824 35918976
(hit 17 46)
(branch 21 33821824 33821824 35918976 35918976
(hit 16 41)
(exclude 93)))))))
(branch 25 1048576 85860064 34603008 102505696
(branch 26 1048576 18751200 68157440 68819680
(branch 7 1048576 18751072 1048704 18751104
(branch 11 1048576 18749024 1050624 18749536
(branch 19 1048576 18224736 1572864 18355808
(branch 5 1048576 18224704 1048608 18224736
(branch 6 1048576 18224640 1048640 18224704
(branch 9 1048576 18224128 1049088 18224640
(branch 10 1048576 18223104 1049600 18224128
(hit 10 112)
(branch 12 1049600 18220032 1053696 18224128
(hit 10 106)
(branch 18 1053696 17961984 1315840 18224128
(hit 11 95)
(exclude 128))))
(branch 10 1049088 18223616 1050112 18224640
(branch 12 1049088 18219520 1053184 18223616
(hit 10 100)
(branch 17 1053184 18092544 1184256 18223616
(hit 11 94)
(exclude 125)))
(branch 12 1050112 18220544 1054208 18224640
(branch 17 1050112 18089472 1181184 18220544
(hit 11 92)
(branch 18 1181184 17958400 1443328 18220544
(hit 11 90)
(exclude 123)))
(branch 17 1054208 18093568 1185280 18224640
(branch 18 1054208 17831424 1316352 18093568
(hit 10 88)
(exclude 128))
(exclude 125)))))
(branch 9 1048640 18224192 1049152 18224704
(branch 10 1048640 18223168 1049664 18224192
(branch 12 1048640 18219072 1052736 18223168
(hit 10 104)
(branch 18 1052736 17961024 1314880 18223168
(hit 11 71)
(branch 24 1314880 1445952 18092096 18223168
(hit 11 69)
(exclude 81))))
(branch 12 1049664 18220096 1053760 18224192
(branch 24 1049664 1442880 17826880 18220096
(hit 11 45)
(exclude 72))
(branch 18 1053760 17962048 1315904 18224192
(branch 24 1053760 1184832 17830976 17962048
(hit 12 57)
(exclude 72))
(exclude 128))))
(branch 10 1049152 18223680 1050176 18224704
(branch 12 1049152 18219584 1053248 18223680
(branch 17 1049152 18088512 1180224 18219584
(hit 12 105)
(branch 18 1180224 17957440 1442368 18219584
(hit 12 101)
(branch 24 1442368 1442368 18219584 18219584
(hit 12 104)
(exclude 69))))
(branch 17 1053248 18092608 1184320 18223680
(branch 18 1053248 17830464 1315392 18092608
(hit 11 65)
(branch 24 1315392 1315392 18092608 18092608
(hit 12 59)
(exclude 81)))
(exclude 125)))
(branch 12 1050176 18220608 1054272 18224704
(branch 17 1050176 18089536 1181248 18220608
(branch 24 1050176 1312320 17827392 18089536
(hit 12 35)
(exclude 72))
(branch 18 1181248 17958464 1443392 18220608
(branch 24 1181248 1181248 17958464 17958464
(hit 15 16)
(exclude 72))
(exclude 123)))
(branch 17 1054272 18093632 1185344 18224704
(branch 18 1054272 17831488 1316416 18093632
(branch 24 1054272 1054272 17831488 17831488
(hit 11 63)
(exclude 72))
(exclude 128))
(exclude 125))))))
(branch 6 1048608 18224672 1048672 18224736
(branch 9 1048608 18224160 1049120 18224672
(branch 10 1048608 18223136 1049632 18224160
(branch 12 1048608 18219040 1052704 18223136
(hit 10 98)
(branch 17 1052704 18092064 1183776 18223136
(hit 11 70)
(branch 24 1183776 1445920 17960992 18223136
(hit 11 67)
(exclude 63))))
(branch 12 1049632 18220064 1053728 18224160
(branch 17 1049632 18088992 1180704 18220064
(hit 12 107)
(branch 18 1180704 17957920 1442848 18220064
(hit 12 99)
(branch 24 1442848 1442848 18220064 18220064
(hit 12 98)
(exclude 55))))
(branch 17 1053728 18093088 1184800 18224160
(branch 18 1053728 17830944 1315872 18093088
(hit 11 64)
(exclude 128))
(branch 18 1184800 17962016 1446944 18224160
(branch 24 1184800 1184800 17962016 17962016
(hit 12 53)
(exclude 63))
(exclude 128)))))
(branch 10 1049120 18223648 1050144 18224672
(branch 12 1049120 18219552 1053216 18223648
(branch 24 1049120 1442336 17826336 18219552
(hit 11 21)
(exclude 52))
(branch 17 1053216 18092576 1184288 18223648
(branch 24 1053216 1315360 17830432 18092576
(hit 12 51)
(exclude 52))
(exclude 125)))
(branch 12 1050144 18220576 1054240 18224672
(branch 17 1050144 18089504 1181216 18220576
(branch 24 1050144 1312288 17827360 18089504
(hit 15 9)
(exclude 52))
(branch 18 1181216 17958432 1443360 18220576
(branch 24 1181216 1181216 17958432 17958432
(hit 12 11)
(exclude 52))
(exclude 123)))
(branch 17 1054240 18093600 1185312 18224672
(branch 18 1054240 17831456 1316384 18093600
(branch 24 1054240 1054240 17831456 17831456
(hit 11 61)
(exclude 52))
(exclude 128))
(exclude 125)))))
(branch 9 1048672 18224224 1049184 18224736
(branch 10 1048672 18223200 1049696 18224224
(branch 12 1048672 18219104 1052768 18223200
(branch 17 1048672 18088032 1179744 18219104
(hit 11 68)
(branch 18 1179744 17956960 1441888 18219104
(hit 11 66)
(exclude 46)))
(branch 17 1052768 18092128 1183840 18223200
(branch 18 1052768 17829984 1314912 18092128
(hit 10 64)
(branch 24 1314912 1314912 18092128 18092128
(hit 10 58)
(exclude 81)))
(branch 18 1183840 17961056 1445984 18223200
(branch 24 1183840 1183840 17961056 17961056
(hit 10 52)
(exclude 63))
(exclude 46))))
(branch 12 1049696 18220128 1053792 18224224
(branch 17 1049696 18089056 1180768 18220128
(branch 24 1049696 1311840 17826912 18089056
(hit 11 35)
(exclude 72))
(branch 18 1180768 17957984 1442912 18220128
(branch 24 1180768 1180768 17957984 17957984
(hit 12 52)
(exclude 72))
(exclude 46)))
(branch 17 1053792 18093152 1184864 18224224
(branch 18 1053792 17831008 1315936 18093152
(branch 24 1053792 1053792 17831008 17831008
(hit 10 56)
(exclude 72))
(exclude 128))
(exclude 42))))
(branch 10 1049184 18223712 1050208 18224736
(branch 12 1049184 18219616 1053280 18223712
(branch 17 1049184 18088544 1180256 18219616
(branch 24 1049184 1311328 17826400 18088544
(hit 12 58)
(exclude 52))
(branch 18 1180256 17957472 1442400 18219616
(branch 24 1180256 1180256 17957472 17957472
(hit 11 11)
(exclude 52))
(exclude 46)))
(branch 17 1053280 18092640 1184352 18223712
(branch 18 1053280 17830496 1315424 18092640
(branch 24 1053280 1053280 17830496 17830496
(hit 10 50)
(exclude 52))
(exclude 40))
(exclude 125)))
(exclude 39)))))
(branch 5 1572864 18355776 1572896 18355808
(branch 6 1572864 18355712 1572928 18355776
(hit 10 94)
(branch 10 1572928 18354752 1573952 18355776
(hit 11 65)
(branch 24 1573952 1578560 18351168 18355776
(hit 11 63)
(exclude 72))))
(branch 6 1572896 18355744 1572960 18355808
(branch 9 1572896 18355232 1573408 18355744
(hit 11 64)
(branch 24 1573408 1578528 18350624 18355744
(hit 11 61)
(exclude 52)))
(branch 9 1572960 18355296 1573472 18355808
(branch 10 1572960 18354272 1573984 18355296
(hit 10 70)
(branch 24 1573984 1578080 18351200 18355296
(hit 10 56)
(exclude 72)))
(branch 10 1573472 18354784 1574496 18355808
(branch 24 1573472 1577568 18350688 18354784
(hit 10 50)
(exclude 52))
(exclude 39))))))
(branch 19 1050624 18225248 1574912 18356320
(branch 5 1050624 18225216 1050656 18225248
(branch 6 1050624 18225152 1050688 18225216
(hit 10 118)
(branch 12 1050688 18221120 1054784 18225216
(hit 10 104)
(branch 18 1054784 17963072 1316928 18225216
(hit 11 71)
(branch 24 1316928 1448000 18094144 18225216
(hit 11 69)
(exclude 81)))))
(branch 6 1050656 18225184 1050720 18225248
(branch 12 1050656 18221088 1054752 18225184
(hit 10 98)
(branch 17 1054752 18094112 1185824 18225184
(hit 11 70)
(branch 24 1185824 1447968 17963040 18225184
(hit 11 67)
(exclude 63))))
(branch 12 1050720 18221152 1054816 18225248
(branch 17 1050720 18090080 1181792 18221152
(hit 11 68)
(branch 18 1181792 17959008 1443936 18221152
(hit 11 66)
(exclude 46)))
(branch 17 1054816 18094176 1185888 18225248
(branch 18 1054816 17832032 1316960 18094176
(hit 10 64)
(branch 24 1316960 1316960 18094176 18094176
(hit 10 58)
(exclude 81)))
(branch 18 1185888 17963104 1448032 18225248
(branch 24 1185888 1185888 17963104 17963104
(hit 10 52)
(exclude 63))
(exclude 46))))))
(branch 12 1574912 18352224 1579008 18356320
(hit 13 66)
(exclude 131))))
(branch 11 1048704 18749056 1050752 18749568
(branch 19 1048704 18224768 1572992 18355840
(branch 9 1048704 18224256 1049216 18224768
(branch 10 1048704 18223232 1049728 18224256
(hit 10 112)
(branch 12 1049728 18220160 1053824 18224256
(hit 10 106)
(branch 18 1053824 17962112 1315968 18224256
(hit 11 95)
(exclude 128))))
(branch 10 1049216 18223744 1050240 18224768
(branch 12 1049216 18219648 1053312 18223744
(hit 10 100)
(branch 17 1053312 18092672 1184384 18223744
(hit 11 94)
(exclude 125)))
(branch 12 1050240 18220672 1054336 18224768
(branch 17 1050240 18089600 1181312 18220672
(hit 11 92)
(branch 18 1181312 17958528 1443456 18220672
(hit 11 90)
(exclude 123)))
(branch 17 1054336 18093696 1185408 18224768
(branch 18 1054336 17831552 1316480 18093696
(hit 10 88)
(exclude 128))
(exclude 125)))))
(branch 12 1572992 18351744 1577088 18355840
(hit 13 90)
(branch 24 1577088 1578624 18354304 18355840
(hit 13 84)
(exclude 112))))
(branch 19 1050752 18225280 1575040 18356352
(branch 24 1050752 1448064 17827968 18225280
(hit 13 108)
(exclude 109))
(branch 12 1575040 18352256 1579136 18356352
(branch 24 1575040 1575040 18352256 18352256
(hit 20 66)
(exclude 109))
(exclude 131)))))
(branch 7 68157440 68819552 68157568 68819584
(branch 11 68157440 68817504 68159488 68819040
(branch 17 68157440 68686432 68288512 68293216
(branch 5 68157440 68686400 68157472 68686432
(hit 13 63)
(branch 12 68157472 68682336 68161568 68686432
(hit 13 49)
(branch 19 68161568 68162144 68685856 68686432
(hit 10 60)
(exclude 64))))
(branch 9 68288512 68292704 68289024 68293216
(hit 10 66)
(branch 12 68289024 68289120 68293120 68293216
(hit 11 11)
(exclude 125))))
(branch 19 68159488 68294752 68683776 68687968
(branch 5 68159488 68294720 68159520 68294752
(hit 13 69)
(exclude 62))
(branch 5 68683776 68687936 68683808 68687968
(branch 12 68683776 68683840 68687872 68687936
(hit 17 58)
(exclude 131))
(exclude 62))))
(branch 9 68157568 68819072 68158080 68817536
(branch 17 68157568 68688000 68288640 68294784
(branch 11 68157568 68685952 68159616 68688000
(hit 17 70)
(branch 12 68159616 68683904 68163712 68688000
(hit 20 108)
(branch 19 68163712 68163712 68688000 68688000
(hit 17 64)
(exclude 131))))
(branch 11 68288640 68292736 68290688 68294784
(hit 16 70)
(branch 12 68290688 68290688 68294784 68294784
(hit 17 98)
(exclude 100))))
(branch 17 68158080 68686464 68289152 68293248
(branch 12 68158080 68682368 68162176 68686464
(hit 19 17)
(branch 19 68162176 68162176 68686464 68686464
(hit 16 64)
(exclude 87)))
(branch 12 68289152 68289152 68293248 68293248
(hit 16 23)
(exclude 125))))))
(branch 26 34603008 35396832 101711872 102242528
(branch 7 34603008 35396704 34603136 35396736
(branch 11 34603008 35394656 34605056 35395680
(branch 18 34603008 35132512 34865152 34870368
(branch 6 34603008 35132448 34603072 35132512
(hit 13 61)
(branch 12 34603072 35128416 34607168 35132512
(hit 13 55)
(branch 19 34607168 34608224 35131456 35132512
(hit 10 62)
(exclude 82))))
(branch 10 34865152 34869344 34866176 34870368
(hit 10 68)
(branch 12 34866176 34866272 34870272 34870368
(hit 11 35)
(exclude 128))))
(branch 19 34605056 34871392 35129344 35133536
(branch 6 34605056 34871328 34605120 34871392
(hit 13 67)
(exclude 80))
(branch 6 35129344 35133472 35129408 35133536
(branch 12 35129344 35129376 35133440 35133472
(hit 17 52)
(exclude 131))
(exclude 80))))
(branch 10 34603136 35395712 34604160 35394688
(branch 18 34603136 35133568 34865280 34871424
(branch 11 34603136 35131520 34605184 35133568
(hit 17 70)
(branch 12 34605184 35129472 34609280 35133568
(hit 20 108)
(branch 19 34609280 34609280 35133568 35133568
(hit 17 64)
(exclude 131))))
(branch 11 34865280 34869376 34867328 34871424
(hit 16 71)
(branch 12 34867328 34867328 34871424 34871424
(hit 17 104)
(exclude 102))))
(branch 18 34604160 35132544 34866304 34870400
(branch 12 34604160 35128448 34608256 35132544
(hit 19 41)
(branch 19 34608256 34608256 35132544 35132544
(hit 16 65)
(exclude 94)))
(branch 12 34866304 34866304 34870400 34870400
(hit 16 47)
(exclude 128)))))
(branch 7 101711872 102242400 101712000 102242432
(branch 5 101711872 102242368 101711904 102242400
(branch 6 101711872 102242304 101711936 102242368
(branch 11 101711872 102240256 101713920 102242304
(hit 17 70)
(branch 12 101713920 102238208 101718016 102242304
(hit 20 108)
(branch 19 101718016 101718016 102242304 102242304
(hit 17 64)
(exclude 131))))
(branch 11 101711936 102240320 101713984 102242368
(branch 12 101711936 102236224 101716032 102240320
(hit 17 68)
(branch 19 101716032 101716032 102240320 102240320
(hit 13 57)
(exclude 82)))
(exclude 80)))
(branch 6 101711904 102242336 101711968 102242400
(branch 11 101711904 102240288 101713952 102242336
(branch 12 101711904 102236192 101716000 102240288
(hit 17 66)
(branch 19 101716000 101716000 102240288 102240288
(hit 13 51)
(exclude 64)))
(exclude 62))
(exclude 47)))
(branch 11 101712000 102240384 101714048 102242432
(hit 17 70)
(branch 12 101714048 102238336 101718144 102242432
(hit 20 108)
(branch 19 101718144 101718144 102242432 102242432
(hit 17 64)
(exclude 131))))))))
(branch 20 16384 393104032 1064960 119425696
(branch 25 16384 359549600 33570816 376195232
(branch 18 16384 359287456 278528 287722144
(branch 5 16384 359287424 16416 357190176
(branch 17 16384 359156352 147456 356665984
(branch 24 16384 342379136 16793600 23612032
(branch 11 16384 342377088 18432 342378624
(branch 7 16384 342376960 16512 342377088
(branch 19 16384 341852672 540672 342376960
(hit 20 75)
(branch 21 540672 340279808 2637824 342376960
(hit 20 73)
(branch 26 2637824 275268096 69746688 342376960
(hit 21 17)
(branch 28 69746688 73941504 338182144 342376960
(hit 21 16)
(exclude 147)))))
(branch 19 16512 341852800 540800 342377088
(branch 21 16512 339755648 2113664 341852800
(hit 20 72)
(branch 28 2113664 73417344 270549120 341852800
(hit 21 14)
(exclude 121)))
(branch 21 540800 340279936 2637952 342377088
(branch 26 540800 273171072 67649664 340279936
(hit 21 12)
(exclude 120))
(branch 26 2637952 275268224 69746816 342377088
(branch 28 2637952 6832768 271073408 275268224
(hit 20 12)
(exclude 121))
(exclude 120)))))
(branch 7 18432 342378496 18560 342378624
(branch 19 18432 341854208 542720 342378496
(branch 21 18432 339757056 2115584 341854208
(hit 20 48)
(branch 22 2115584 337659904 6309888 341854208
(hit 24 81)
(branch 26 6309888 274745344 73418752 341854208
(hit 24 69)
(branch 28 73418752 73418752 341854208 341854208
(hit 24 39)
(exclude 140)))))
(branch 21 542720 340281344 2639872 342378496
(branch 22 542720 336087040 4737024 340281344
(hit 21 6)
(exclude 139))
(branch 22 2639872 338184192 6834176 342378496
(branch 26 2639872 271075328 69748736 338184192
(hit 27 5)
(branch 28 69748736 69748736 338184192 338184192
(hit 24 37)
(exclude 147)))
(exclude 139))))
(branch 19 18560 341854336 542848 342378624
(branch 21 18560 339757184 2115712 341854336
(branch 22 18560 335562880 4212864 339757184
(hit 21 19)
(branch 26 4212864 272648320 71321728 339757184
(hit 21 18)
(exclude 111)))
(branch 22 2115712 337660032 6310016 341854336
(branch 28 2115712 69224576 270551168 337660032
(hit 24 36)
(exclude 121))
(branch 26 6310016 274745472 73418880 341854336
(branch 28 6310016 6310016 274745472 274745472
(hit 21 93)
(exclude 121))
(exclude 111))))
(branch 21 542848 340281472 2640000 342378624
(branch 22 542848 336087168 4737152 340281472
(branch 26 542848 268978304 67651712 336087168
(hit 24 24)
(exclude 120))
(exclude 139))
(branch 22 2640000 338184320 6834304 342378624
(branch 26 2640000 271075456 69748864 338184320
(branch 28 2640000 2640000 271075456 271075456
(hit 21 92)
(exclude 121))
(exclude 120))
(exclude 139))))))
(branch 9 16793600 23611520 16794112 23609984
(branch 11 16793600 23609472 16795648 23611520
(hit 20 117)
(branch 19 16795648 23087232 17319936 23611520
(hit 21 93)
(branch 22 17319936 19417216 21514240 23611520
(hit 21 92)
(exclude 139))))
(branch 7 16794112 23609856 16794240 23609984
(hit 17 90)
(branch 22 16794240 19415680 20988544 23609984
(hit 17 76)
(exclude 92)))))
(branch 24 147456 339888768 16924672 21121664
(branch 9 147456 339888256 147968 339886720
(branch 7 147456 339888128 147584 339888256
(hit 20 97)
(branch 11 147584 339886208 149632 339888256
(hit 20 96)
(branch 22 149632 335693952 4343936 339888256
(hit 21 19)
(branch 26 4343936 272779392 71452800 339888256
(hit 21 18)
(exclude 111)))))
(branch 22 147968 335692416 4342272 339886720
(hit 17 16)
(exclude 127)))
(branch 9 16924672 21121152 16925184 21119616
(branch 7 16924672 21121024 16924800 21121152
(hit 17 114)
(exclude 118))
(branch 7 16925184 21119488 16925312 21119616
(branch 22 16925184 16925184 21119488 21119488
(hit 10 16)
(exclude 127))
(exclude 118)))))
(branch 24 16416 340412960 16793632 21645856
(branch 9 16416 340412448 16928 340410912
(branch 17 16416 340281376 147488 339888160
(branch 11 16416 340279328 18464 340281376
(hit 20 49)
(branch 19 18464 339757088 542752 340281376
(hit 20 48)
(branch 22 542752 336087072 4737056 340281376
(hit 21 6)
(exclude 139))))
(branch 26 147488 272779296 67256352 339888160
(hit 17 10)
(exclude 65)))
(branch 17 16928 340279840 148000 339886624
(branch 22 16928 336085536 4211232 340279840
(hit 17 14)
(branch 26 4211232 273170976 71320096 340279840
(hit 17 8)
(exclude 53)))
(branch 22 148000 335692320 4342304 339886624
(branch 26 148000 268583456 67256864 335692320
(hit 13 21)
(exclude 65))
(exclude 127))))
(branch 9 16793632 21645344 16794144 21643808
(branch 17 16793632 21514272 16924704 21121056
(branch 11 16793632 21512224 16795680 21514272
(hit 19 53)
(branch 19 16795680 20989984 17319968 21514272
(hit 19 51)
(branch 22 17319968 17319968 21514272 21514272
(hit 19 9)
(exclude 139))))
(branch 11 16924704 21119008 16926752 21121056
(hit 13 18)
(branch 22 16926752 16926752 21121056 21121056
(hit 13 97)
(exclude 59))))
(branch 17 16794144 21512736 16925216 21119520
(branch 19 16794144 20988448 17318432 21512736
(hit 13 12)
(branch 22 17318432 17318432 21512736 21512736
(hit 16 15)
(exclude 51)))
(branch 22 16925216 16925216 21119520 21119520
(hit 10 16)
(exclude 127))))))
(branch 21 278528 285624992 2375680 287591040
(branch 7 278528 285624864 278656 285624960
(branch 11 278528 285622816 280576 285624352
(branch 24 278528 268845600 17055744 17187360
(hit 13 21)
(hit 11 23))
(branch 28 280576 17188896 268716032 268847136
(hit 13 97)
(branch 5 268716032 268847104 268716064 268847136
(hit 17 102)
(branch 17 268716064 268716064 268847136 268847136
(hit 19 44)
(exclude 58)))))
(branch 9 278656 285624448 279168 285622912
(branch 24 278656 268847232 17055872 17188992
(hit 17 102)
(branch 17 17055872 17057920 17186944 17188992
(hit 17 106)
(exclude 118)))
(branch 24 279168 268845696 17056384 17187456
(branch 17 279168 268714624 410240 268845696
(hit 19 46)
(branch 28 410240 410240 268845696 268845696
(hit 13 96)
(exclude 88)))
(branch 17 17056384 17056384 17187456 17187456
(hit 13 117)
(exclude 118)))))
(branch 9 2375680 287590528 2376192 287588992
(branch 28 2375680 19155072 270811136 270813312
(hit 17 106)
(branch 7 270811136 270813184 270811264 270813312
(hit 21 47)
(exclude 121)))
(branch 24 2376192 270811776 19153408 19153536
(branch 7 2376192 270811648 2376320 270811776
(hit 19 76)
(branch 28 2376320 2376320 270811776 270811776
(hit 19 13)
(exclude 121)))
(branch 7 19153408 19153408 19153536 19153536
(hit 16 90)
(exclude 90))))))
(branch 18 33570816 375933088 33832960 304367776
(branch 5 33570816 375933056 33570848 373835808
(branch 7 33570816 375932928 33570944 375933056
(branch 11 33570816 375930880 33572864 375932928
(branch 19 33570816 375406592 34095104 375930880
(branch 21 33570816 373309440 35667968 375406592
(hit 20 27)
(branch 22 35667968 371212288 39862272 375406592
(hit 21 5)
(branch 26 39862272 308297728 106971136 375406592
(hit 21 4)
(exclude 149))))
(branch 21 34095104 373833728 36192256 375930880
(branch 22 34095104 369639424 38289408 373833728
(hit 21 11)
(branch 28 38289408 105398272 306724864 373833728
(hit 21 10)
(exclude 148)))
(branch 22 36192256 371736576 40386560 375930880
(branch 26 36192256 304627712 103301120 371736576
(hit 24 99)
(branch 28 103301120 103301120 371736576 371736576
(hit 24 97)
(exclude 147)))
(branch 26 40386560 308822016 107495424 375930880
(branch 28 40386560 40386560 308822016 308822016
(hit 24 96)
(exclude 148))
(exclude 149)))))
(branch 19 33572864 375408640 34097152 375932928
(branch 21 33572864 373311488 35670016 375408640
(branch 28 33572864 104876032 302008320 373311488
(hit 21 8)
(exclude 141))
(branch 22 35670016 371214336 39864320 375408640
(branch 28 35670016 102778880 304105472 371214336
(hit 24 79)
(exclude 141))
(branch 26 39864320 308299776 106973184 375408640
(branch 28 39864320 39864320 308299776 308299776
(hit 27 16)
(exclude 141))
(exclude 149))))
(branch 21 34097152 373835776 36194304 375932928
(branch 22 34097152 369641472 38291456 373835776
(branch 28 34097152 101206016 302532608 369641472
(hit 20 6)
(exclude 141))
(exclude 139))
(branch 22 36194304 371738624 40388608 375932928
(branch 26 36194304 304629760 103303168 371738624
(branch 28 36194304 36194304 304629760 304629760
(hit 24 19)
(exclude 141))
(exclude 138))
(exclude 139)))))
(branch 11 33570944 375931008 33572992 375933056
(branch 19 33570944 375406720 34095232 375931008
(branch 21 33570944 373309568 35668096 375406720
(branch 22 33570944 369115264 37765248 373309568
(hit 24 93)
(branch 26 37765248 306200704 104874112 373309568
(hit 24 57)
(branch 28 104874112 104874112 373309568 373309568
(hit 24 33)
(exclude 122))))
(branch 22 35668096 371212416 39862400 375406720
(branch 28 35668096 102776960 304103552 371212416
(hit 27 10)
(exclude 121))
(branch 26 39862400 308297856 106971264 375406720
(branch 28 39862400 39862400 308297856 308297856
(hit 24 55)
(exclude 121))
(exclude 149))))
(branch 21 34095232 373833856 36192384 375931008
(branch 22 34095232 369639552 38289536 373833856
(branch 26 34095232 302530688 101204096 369639552
(hit 27 4)
(exclude 120))
(branch 26 38289536 306724992 105398400 373833856
(branch 28 38289536 38289536 306724992 306724992
(hit 24 31)
(exclude 148))
(exclude 120)))
(branch 22 36192384 371736704 40386688 375931008
(branch 26 36192384 304627840 103301248 371736704
(branch 28 36192384 36192384 304627840 304627840
(hit 24 18)
(exclude 121))
(exclude 120))
(exclude 119))))
(branch 19 33572992 375408768 34097280 375933056
(branch 21 33572992 373311616 35670144 375408768
(branch 22 33572992 369117312 37767296 373311616
(branch 28 33572992 100681856 302008448 369117312
(hit 21 69)
(exclude 141))
(branch 26 37767296 306202752 104876160 373311616
(branch 28 37767296 37767296 306202752 306202752
(hit 24 30)
(exclude 141))
(exclude 111)))
(exclude 110))
(branch 21 34097280 373835904 36194432 375933056
(branch 22 34097280 369641600 38291584 373835904
(branch 26 34097280 302532736 101206144 369641600
(branch 28 34097280 34097280 302532736 302532736
(hit 21 68)
(exclude 141))
(exclude 120))
(exclude 139))
(exclude 110)))))
(branch 11 33570848 373833760 33572896 373835808
(branch 19 33570848 373309472 34095136 373833760
(hit 20 51)
(branch 22 34095136 369639456 38289440 373833760
(hit 21 11)
(branch 28 38289440 105398304 306724896 373833760
(hit 21 10)
(exclude 148))))
(branch 19 33572896 373311520 34097184 373835808
(branch 28 33572896 104876064 302008352 373311520
(hit 21 8)
(exclude 141))
(branch 22 34097184 369641504 38291488 373835808
(branch 28 34097184 101206048 302532640 369641504
(hit 20 6)
(exclude 141))
(exclude 139)))))
(branch 5 33832960 304367744 33832992 302270496
(branch 7 33832960 304367616 33833088 304367744
(branch 11 33832960 304365568 33835008 304367616
(hit 17 42)
(branch 28 33835008 35932160 302270464 304367616
(hit 21 46)
(exclude 141)))
(branch 11 33833088 304365696 33835136 304367744
(branch 21 33833088 302268544 35930240 304365696
(hit 21 45)
(branch 28 35930240 35930240 304365696 304365696
(hit 21 44)
(exclude 121)))
(branch 21 33835136 302270592 35932288 304367744
(branch 28 33835136 33835136 302270592 302270592
(hit 17 104)
(exclude 141))
(exclude 110))))
(branch 11 33832992 302268448 33835040 302270496
(hit 19 52)
(branch 28 33835040 33835040 302270496 302270496
(hit 19 7)
(exclude 141))))))
(branch 25 1064960 85871264 34619392 102516896
(branch 26 1064960 18762400 68173824 68831904
(branch 19 1064960 18238112 1589248 18369184
(branch 7 1064960 18237984 1065088 18238080
(branch 9 1064960 18237472 1065472 18235936
(branch 11 1064960 18235424 1067008 18237472
(hit 10 108)
(branch 17 1067008 18106400 1198080 18237472
(hit 13 111)
(exclude 137)))
(branch 5 1065472 18235904 1065504 18235936
(hit 10 114)
(branch 24 1065504 1458720 17842720 18235936
(hit 11 21)
(exclude 52))))
(branch 11 1065088 18236032 1067136 18237568
(branch 17 1065088 18104960 1196160 18236032
(hit 13 117)
(branch 24 1196160 1458816 17973376 18236032
(hit 13 96)
(exclude 118)))
(branch 17 1067136 18106496 1198208 18237568
(branch 24 1067136 1329280 17844352 18106496
(hit 17 104)
(exclude 109))
(exclude 137))))
(branch 5 1589248 18369152 1589280 18369056
(branch 9 1589248 18368640 1589760 18367104
(branch 7 1589248 18368512 1589376 18368640
(hit 17 118)
(branch 11 1589376 18366592 1591424 18368640
(hit 17 112)
(branch 24 1591424 1591424 18368640 18368640
(hit 20 66)
(exclude 109))))
(branch 7 1589760 18366976 1589888 18367104
(hit 16 91)
(branch 24 1589888 1589888 18367104 18367104
(hit 19 15)
(exclude 91))))
(branch 9 1589280 18368544 1589792 18367008
(branch 11 1589280 18366496 1591328 18368544
(hit 16 67)
(branch 24 1591328 1591328 18368544 18368544
(hit 17 52)
(exclude 61)))
(branch 24 1589792 1589792 18367008 18367008
(hit 16 9)
(exclude 52)))))
(branch 5 68173824 68831872 68173856 68831776
(branch 17 68173824 68700800 68304896 68307584
(branch 9 68173824 68700288 68174336 68698752
(branch 7 68173824 68700160 68173952 68700288
(hit 20 111)
(branch 19 68173952 68176000 68698240 68700288
(hit 20 69)
(exclude 120)))
(branch 7 68174336 68698624 68174464 68698752
(hit 19 77)
(branch 19 68174464 68174464 68698752 68698752
(hit 19 70)
(exclude 120))))
(branch 9 68304896 68307072 68305408 68305536
(branch 11 68304896 68305024 68306944 68307072
(hit 17 108)
(exclude 137))
(branch 7 68305408 68305408 68305536 68305536
(hit 13 19)
(exclude 89))))
(branch 11 68173856 68829728 68175904 68831264
(branch 17 68173856 68698656 68304928 68305440
(branch 9 68173856 68698144 68174368 68698656
(hit 17 66)
(branch 19 68174368 68174368 68698656 68698656
(hit 13 6)
(exclude 50)))
(exclude 65))
(exclude 62))))
(branch 18 34619392 102254752 34881536 34883744
(branch 5 34619392 102254720 34619424 102254624
(branch 7 34619392 102254592 34619520 102254720
(hit 20 111)
(branch 19 34619520 101730432 35143808 102254720
(hit 21 69)
(branch 26 35143808 35145856 102252672 102254720
(hit 21 68)
(exclude 120))))
(branch 11 34619424 102252576 34621472 102254624
(hit 17 66)
(branch 26 34621472 35145760 101730336 102254624
(hit 17 52)
(exclude 62))))
(branch 5 34881536 34883712 34881568 34883616
(hit 17 104)
(branch 11 34881568 34881568 34883616 34883616
(hit 16 66)
(exclude 60)))))))
(branch 22 8192 389967040 4202496 392850560
(branch 10 8192 389966016 9216 322839744
(branch 17 8192 389834944 139264 353790144
(branch 24 8192 373057728 16785408 20736192
(branch 6 8192 373057664 8256 373041216
(branch 18 8192 372795520 270336 305424512
(branch 20 8192 371746944 1056768 102262912
(branch 7 8192 371746816 8320 371746944
(branch 11 8192 371744768 10240 371746816
(branch 14 8192 371728384 24576 371744768
(branch 19 8192 371204096 532480 371728384
(hit 20 3)
(branch 21 532480 369631232 2629632 371728384
(hit 21 35)
(branch 26 2629632 304619520 69738496 371728384
(hit 20 55)
(branch 28 69738496 103292928 338173952 371728384
(hit 21 34)
(exclude 147)))))
(branch 19 24576 371220480 548864 371744768
(branch 25 24576 337666048 33579008 371220480
(hit 21 0)
(branch 26 33579008 304111616 100687872 371220480
(hit 20 0)
(exclude 146)))
(branch 21 548864 369647616 2646016 371744768
(branch 25 548864 336093184 34103296 369647616
(hit 24 87)
(branch 26 34103296 302538752 101212160 369647616
(hit 24 85)
(exclude 146)))
(branch 25 2646016 338190336 36200448 371744768
(branch 26 2646016 271081472 69754880 338190336
(hit 24 61)
(branch 28 69754880 69754880 338190336 338190336
(hit 27 11)
(exclude 147)))
(branch 26 36200448 304635904 103309312 371744768
(branch 28 36200448 36200448 304635904 304635904
(hit 24 21)
(exclude 143))
(exclude 146))))))
(branch 14 10240 371730432 26624 371746816
(branch 19 10240 371206144 534528 371730432
(branch 26 10240 304097280 67119104 371206144
(hit 20 54)
(branch 28 67119104 102770688 335554560 371206144
(hit 21 32)
(exclude 136)))
(branch 21 534528 369633280 2631680 371730432
(branch 26 534528 302524416 67643392 369633280
(hit 21 30)
(branch 28 67643392 101197824 336078848 369633280
(hit 20 30)
(exclude 136)))
(exclude 133)))
(branch 19 26624 371222528 550912 371746816
(branch 25 26624 337668096 33581056 371222528
(branch 26 26624 270559232 67135488 337668096
(hit 21 47)
(branch 28 67135488 69232640 335570944 337668096
(hit 24 78)
(exclude 136)))
(branch 26 33581056 304113664 100689920 371222528
(branch 28 33581056 35678208 302016512 304113664
(hit 21 46)
(exclude 141))
(exclude 146)))
(branch 21 550912 369649664 2648064 371746816
(branch 25 550912 336095232 34105344 369649664
(branch 26 550912 268986368 67659776 336095232
(hit 24 84)
(branch 28 67659776 67659776 336095232 336095232
(hit 21 71)
(exclude 136)))
(branch 26 34105344 302540800 101214208 369649664
(branch 28 34105344 34105344 302540800 302540800
(hit 21 70)
(exclude 141))
(exclude 146)))
(exclude 133)))))
(branch 11 8320 371744896 10368 371746944
(branch 14 8320 371728512 24704 371744896
(branch 19 8320 371204224 532608 371728512
(branch 21 8320 369107072 2105472 371204224
(hit 24 91)
(branch 25 2105472 337649792 35659904 371204224
(hit 24 51)
(branch 26 35659904 304095360 102768768 371204224
(hit 20 78)
(branch 28 102768768 102768768 371204224 371204224
(hit 24 9)
(exclude 116)))))
(branch 21 532608 369631360 2629760 371728512
(branch 25 532608 336076928 34087040 369631360
(hit 27 1)
(exclude 115))
(branch 25 2629760 338174080 36184192 371728512
(branch 26 2629760 271065216 69738624 338174080
(hit 21 36)
(branch 28 69738624 69738624 338174080 338174080
(hit 24 7)
(exclude 147)))
(exclude 115))))
(branch 19 24704 371220608 548992 371744896
(branch 21 24704 369123456 2121856 371220608
(branch 25 24704 335569024 33579136 369123456
(hit 21 21)
(branch 26 33579136 302014592 100688000 369123456
(hit 21 45)
(exclude 146)))
(branch 25 2121856 337666176 35676288 371220608
(branch 28 2121856 69230720 270557312 337666176
(hit 24 48)
(exclude 121))
(branch 26 35676288 304111744 102785152 371220608
(branch 28 35676288 35676288 304111744 304111744
(hit 21 44)
(exclude 121))
(exclude 146))))
(branch 21 548992 369647744 2646144 371744896
(branch 25 548992 336093312 34103424 369647744
(branch 26 548992 268984448 67657856 336093312
(hit 24 60)
(exclude 120))
(exclude 115))
(branch 25 2646144 338190464 36200576 371744896
(branch 26 2646144 271081600 69755008 338190464
(branch 28 2646144 2646144 271081600 271081600
(hit 21 94)
(exclude 121))
(exclude 120))
(exclude 115)))))
(branch 14 10368 371730560 26752 371746944
(branch 19 10368 371206272 534656 371730560
(branch 21 10368 369109120 2107520 371206272
(branch 26 10368 302000256 67119232 369109120
(hit 21 43)
(branch 28 67119232 100673664 335554688 369109120
(hit 21 67)
(exclude 136)))
(branch 25 2107520 337651840 35661952 371206272
(branch 26 2107520 270542976 69216384 337651840
(hit 21 42)
(branch 28 69216384 69216384 337651840 337651840
(hit 24 6)
(exclude 136)))
(exclude 110)))
(branch 21 534656 369633408 2631808 371730560
(branch 25 534656 336078976 34089088 369633408
(branch 26 534656 268970112 67643520 336078976
(hit 24 0)
(branch 28 67643520 67643520 336078976 336078976
(hit 21 66)
(exclude 136)))
(exclude 115))
(exclude 133)))
(branch 19 26752 371222656 551040 371746944
(branch 21 26752 369125504 2123904 371222656
(branch 25 26752 335571072 33581184 369125504
(branch 26 26752 268462208 67135616 335571072
(hit 20 21)
(branch 28 67135616 67135616 335571072 335571072
(hit 20 19)
(exclude 136)))
(branch 26 33581184 302016640 100690048 369125504
(branch 28 33581184 33581184 302016640 302016640
(hit 20 43)
(exclude 141))
(exclude 146)))
(branch 25 2123904 337668224 35678336 371222656
(branch 26 2123904 270559360 69232768 337668224
(branch 28 2123904 2123904 270559360 270559360
(hit 20 42)
(exclude 121))
(exclude 105))
(exclude 110)))
(branch 21 551040 369649792 2648192 371746944
(branch 25 551040 336095360 34105472 369649792
(branch 26 551040 268986496 67659904 336095360
(branch 28 551040 551040 268986496 268986496
(hit 20 66)
(exclude 104))
(exclude 120))
(exclude 115))
(exclude 133))))))
(branch 7 1056768 102262784 1056896 102262912
(branch 14 1056768 102246400 1073152 102262784
(hit 20 109)
(branch 25 1073152 68708352 34627584 102262784
(hit 21 71)
(branch 26 34627584 35153920 101736448 102262784
(hit 21 70)
(exclude 146))))
(branch 14 1056896 102246528 1073280 102262912
(branch 19 1056896 101722240 1581184 102246528
(hit 21 67)
(branch 25 1581184 68692096 35135616 102246528
(hit 21 66)
(exclude 115)))
(branch 19 1073280 101738624 1597568 102262912
(branch 25 1073280 68184192 34627712 101738624
(hit 20 69)
(branch 26 34627712 34629760 101736576 101738624
(hit 20 67)
(exclude 146)))
(branch 25 1597568 68708480 35152000 102262912
(branch 26 1597568 1599616 68706432 68708480
(hit 20 66)
(exclude 120))
(exclude 115))))))
(branch 20 270336 304375936 1318912 34891904
(branch 7 270336 304375808 270464 304375936
(branch 11 270336 304373760 272384 304375808
(hit 20 105)
(branch 14 272384 304359424 288768 304375808
(hit 20 103)
(branch 25 288768 270821376 33843200 304375808
(hit 21 47)
(branch 28 33843200 35940352 302278656 304375808
(hit 21 46)
(exclude 141)))))
(branch 11 270464 304373888 272512 304375936
(branch 14 270464 304357504 286848 304373888
(hit 20 102)
(branch 21 286848 302276736 2384000 304373888
(hit 21 45)
(branch 28 2384000 35938432 270819456 304373888
(hit 21 44)
(exclude 121))))
(branch 14 272512 304359552 288896 304375936
(branch 21 272512 302262400 2369664 304359552
(hit 21 43)
(branch 25 2369664 270805120 35924096 304359552
(hit 21 42)
(exclude 110)))
(branch 21 288896 302278784 2386048 304375936
(branch 25 288896 268724352 33843328 302278784
(hit 20 45)
(branch 28 33843328 33843328 302278784 302278784
(hit 20 43)
(exclude 141)))
(branch 25 2386048 270821504 35940480 304375936
(branch 28 2386048 2386048 270821504 270821504
(hit 20 42)
(exclude 121))
(exclude 110))))))
(branch 11 1318912 34889856 1320960 34891904
(hit 17 110)
(exclude 132))))
(branch 18 8256 372779072 270400 305408064
(branch 20 8256 371730496 1056832 102246464
(branch 11 8256 371728448 10304 371730496
(branch 19 8256 371204160 532544 371728448
(hit 20 57)
(branch 21 532544 369631296 2629696 371728448
(hit 21 35)
(branch 26 2629696 304619584 69738560 371728448
(hit 20 55)
(branch 28 69738560 103292992 338174016 371728448
(hit 21 34)
(exclude 147)))))
(branch 19 10304 371206208 534592 371730496
(branch 26 10304 304097344 67119168 371206208
(hit 20 54)
(branch 28 67119168 102770752 335554624 371206208
(hit 21 32)
(exclude 136)))
(branch 21 534592 369633344 2631744 371730496
(branch 26 534592 302524480 67643456 369633344
(hit 21 30)
(branch 28 67643456 101197888 336078912 369633344
(hit 20 30)
(exclude 136)))
(exclude 133))))
(branch 11 1056832 102244416 1058880 102246464
(hit 17 68)
(branch 25 1058880 68692032 34613312 102246464
(hit 17 58)
(exclude 80))))
(branch 20 270400 304359488 1318976 34875456
(branch 25 270400 270805056 33824832 304359488
(hit 17 34)
(exclude 83))
(branch 11 1318976 34873408 1321024 34875456
(branch 25 1318976 1318976 34873408 34873408
(hit 10 34)
(exclude 83))
(exclude 132)))))
(branch 6 16785408 20736128 16785472 20719680
(branch 18 16785408 20473984 17047552 20211840
(branch 20 16785408 19425408 17833984 18376832
(branch 11 16785408 19423360 16787456 19425408
(hit 21 94)
(branch 19 16787456 18901120 17311744 19425408
(hit 20 91)
(branch 21 17311744 17328256 19408896 19425408
(hit 20 90)
(exclude 133))))
(branch 7 17833984 18376704 17834112 18376832
(hit 17 118)
(branch 11 17834112 18374784 17836160 18376832
(hit 17 112)
(exclude 109))))
(branch 20 17047552 19163264 18096128 18114688
(branch 7 17047552 19163136 17047680 19163264
(hit 17 116)
(exclude 113))
(branch 7 18096128 18114560 18096256 18114688
(branch 11 18096128 18112512 18098176 18114560
(hit 13 105)
(exclude 132))
(exclude 113))))
(branch 18 16785472 20457536 17047616 20195392
(branch 20 16785472 19408960 17834048 18360384
(branch 11 16785472 19406912 16787520 19408960
(hit 19 59)
(branch 19 16787520 18884672 17311808 19408960
(hit 19 57)
(branch 21 17311808 17311808 19408960 19408960
(hit 19 33)
(exclude 133))))
(branch 11 17834048 18358336 17836096 18360384
(hit 16 69)
(branch 19 17836096 17836096 18360384 18360384
(hit 13 109)
(exclude 79))))
(branch 20 17047616 19146816 18096192 18098240
(branch 11 17047616 19144768 17049664 19146816
(hit 13 42)
(branch 21 17049664 17049664 19146816 19146816
(hit 13 103)
(exclude 78)))
(branch 11 18096192 18096192 18098240 18098240
(hit 10 110)
(exclude 132))))))
(branch 24 139264 337012928 16916480 18245824
(branch 6 139264 337012864 139328 336996416
(branch 18 139264 336750720 401408 269904000
(branch 20 139264 335702144 1187840 68315264
(branch 11 139264 335700096 141312 335702144
(hit 21 21)
(branch 26 141312 268593280 67250176 335702144
(hit 20 21)
(branch 28 67250176 67266688 335685632 335702144
(hit 20 19)
(exclude 136))))
(branch 11 1187840 68313216 1189888 68315264
(hit 17 108)
(branch 14 1189888 68298880 1206272 68315264
(hit 17 98)
(exclude 137))))
(branch 20 401408 268855424 1449984 1468544
(branch 14 401408 268839040 417792 268855424
(hit 17 96)
(exclude 142))
(branch 11 1449984 1466496 1452032 1468544
(branch 14 1449984 1450112 1466368 1466496
(hit 13 102)
(exclude 142))
(exclude 132))))
(branch 18 139328 336734272 401472 269887552
(branch 20 139328 335685696 1187904 68298816
(branch 11 139328 335683648 141376 335685696
(hit 19 58)
(branch 26 141376 268576832 67250240 335685696
(hit 19 20)
(branch 28 67250240 67250240 335685696 335685696
(hit 19 18)
(exclude 136))))
(branch 11 1187904 68296768 1189952 68298816
(hit 16 68)
(branch 26 1189952 1189952 68298816 68298816
(hit 13 109)
(exclude 77))))
(branch 20 401472 268838976 1450048 1452096
(branch 11 401472 268836928 403520 268838976
(hit 13 45)
(branch 28 403520 403520 268838976 268838976
(hit 13 103)
(exclude 76)))
(branch 11 1450048 1450048 1452096 1452096
(hit 10 110)
(exclude 132)))))
(branch 6 16916480 18245760 16916544 18229312
(branch 7 16916480 18245632 16916608 18245760
(branch 11 16916480 18243584 16918528 18245632
(branch 14 16916480 18227200 16932864 18243584
(hit 10 96)
(branch 18 16932864 17981440 17195008 18243584
(hit 13 99)
(exclude 142)))
(branch 14 16918528 18229248 16934912 18245632
(branch 18 16918528 17967104 17180672 18229248
(hit 13 109)
(branch 20 17180672 17180672 18229248 18229248
(hit 13 103)
(exclude 132)))
(branch 18 16934912 17983488 17197056 18245632
(branch 20 16934912 16934912 17983488 17983488
(hit 17 114)
(exclude 137))
(exclude 142))))
(branch 11 16916608 18243712 16918656 18245760
(branch 14 16916608 18227328 16932992 18243712
(branch 18 16916608 17965184 17178752 18227328
(hit 13 115)
(exclude 113))
(exclude 118))
(branch 14 16918656 18229376 16935040 18245760
(branch 18 16918656 17967232 17180800 18229376
(branch 20 16918656 16918656 17967232 17967232
(hit 17 100)
(exclude 109))
(exclude 113))
(exclude 118))))
(branch 11 16916544 18227264 16918592 18229312
(hit 10 110)
(branch 18 16918592 17967168 17180736 18229312
(hit 13 109)
(branch 20 17180736 17180736 18229312 18229312
(hit 13 103)
(exclude 132)))))))
(branch 17 9216 322708672 140288 286663872
(branch 24 9216 305931456 16786432 20718784
(branch 20 9216 304882880 1057792 35398848
(branch 6 9216 304882816 9280 304882752
(branch 18 9216 304620672 271360 304358528
(branch 7 9216 304620544 9344 304620672
(hit 20 79)
(branch 19 9344 304096384 533632 304620672
(hit 20 78)
(branch 25 533632 271066240 34088064 304620672
(hit 21 36)
(exclude 115))))
(branch 21 271360 302261376 2368512 304358528
(hit 17 40)
(exclude 130)))
(branch 18 9280 304620608 271424 304358464
(branch 21 9280 302523456 2106432 304620608
(hit 17 38)
(branch 25 2106432 271066176 35660864 304620608
(hit 17 32)
(exclude 73)))
(branch 21 271424 302261312 2368576 304358464
(branch 25 271424 268706880 33825856 302261312
(hit 13 45)
(exclude 83))
(exclude 130))))
(branch 6 1057792 35398784 1057856 35398720
(branch 18 1057792 35136640 1319936 34874496
(branch 7 1057792 35136512 1057920 35136640
(hit 19 83)
(branch 19 1057920 34612352 1582208 35136640
(hit 19 71)
(branch 25 1582208 1582208 35136640 35136640
(hit 19 39)
(exclude 115))))
(branch 7 1319936 34874368 1320064 34874496
(hit 13 43)
(branch 25 1320064 1320064 34874496 34874496
(hit 13 102)
(exclude 97))))
(branch 18 1057856 35136576 1320000 34874432
(branch 19 1057856 34612288 1582144 35136576
(hit 13 30)
(branch 25 1582144 1582144 35136576 35136576
(hit 16 33)
(exclude 70)))
(branch 25 1320000 1320000 34874432 34874432
(hit 10 34)
(exclude 83)))))
(branch 7 16786432 20718656 16786560 20718720
(branch 21 16786432 18621504 18883584 19670080
(branch 18 16786432 18359360 17048576 18097216
(branch 6 16786432 18359296 16786496 18359360
(hit 16 93)
(branch 20 16786496 17310784 17835072 18359360
(hit 16 39)
(exclude 72)))
(branch 6 17048576 18097152 17048640 18097216
(hit 10 116)
(branch 20 17048640 17048640 18097216 18097216
(hit 10 40)
(exclude 72))))
(branch 18 18883584 19407936 19145728 19145792
(branch 6 18883584 19407872 18883648 19407936
(hit 17 92)
(branch 19 18883648 18883648 19407936 19407936
(hit 13 36)
(exclude 71)))
(exclude 130)))
(branch 18 16786560 20456576 17048704 20194432
(branch 20 16786560 19408000 17835136 18359424
(branch 21 16786560 17310848 18883712 19408000
(hit 17 82)
(exclude 99))
(branch 19 17835136 17835136 18359424 18359424
(hit 13 115)
(exclude 98)))
(exclude 113))))
(branch 28 140288 18228416 268575744 268838080
(branch 6 140288 18228352 140352 18228288
(branch 7 140288 18228224 140416 18228352
(hit 10 116)
(branch 18 140416 17966208 402560 18228352
(hit 13 115)
(branch 24 402560 1451136 17179776 18228352
(hit 13 102)
(exclude 113))))
(branch 20 140352 17179712 1188928 18228288
(hit 11 47)
(branch 24 1188928 1451072 17966144 18228288
(hit 11 45)
(exclude 72))))
(branch 7 268575744 268837952 268575872 268838016
(hit 13 45)
(branch 18 268575872 268575872 268838016 268838016
(hit 19 22)
(exclude 95))))))
(branch 24 4202496 376073344 20979712 23751808
(branch 10 4202496 376072320 4203520 308946048
(branch 17 4202496 375941248 4333568 339896448
(branch 7 4202496 375941120 4202624 375941248
(branch 11 4202496 375939072 4204544 375941120
(branch 14 4202496 375922688 4218880 375939072
(branch 19 4202496 375398400 4726784 375922688
(branch 21 4202496 373301248 6299648 375398400
(hit 21 3)
(branch 25 6299648 341843968 39854080 375398400
(hit 21 1)
(branch 26 39854080 308289536 106962944 375398400
(hit 20 1)
(exclude 149))))
(branch 21 4726784 373825536 6823936 375922688
(branch 25 4726784 340271104 38281216 373825536
(hit 24 105)
(branch 28 38281216 105390080 306716672 373825536
(hit 24 103)
(exclude 148)))
(branch 25 6823936 342368256 40378368 375922688
(branch 26 6823936 275259392 73932800 342368256
(hit 21 41)
(branch 28 73932800 73932800 342368256 342368256
(hit 24 102)
(exclude 147)))
(branch 26 40378368 308813824 107487232 375922688
(branch 28 40378368 40378368 308813824 308813824
(hit 21 40)
(exclude 148))
(exclude 149)))))
(branch 19 4218880 375414784 4743168 375939072
(branch 21 4218880 373317632 6316032 375414784
(branch 25 4218880 339763200 37773312 373317632
(hit 20 24)
(branch 26 37773312 306208768 104882176 373317632
(hit 21 2)
(exclude 146)))
(exclude 145))
(branch 21 4743168 373841920 6840320 375939072
(branch 25 4743168 340287488 38297600 373841920
(branch 26 4743168 273178624 71852032 340287488
(hit 24 63)
(branch 28 71852032 71852032 340287488 340287488
(hit 24 45)
(exclude 144)))
(branch 26 38297600 306733056 105406464 373841920
(branch 28 38297600 38297600 306733056 306733056
(hit 27 17)
(exclude 148))
(exclude 146)))
(exclude 145))))
(branch 14 4204544 375924736 4220928 375941120
(branch 19 4204544 375400448 4728832 375924736
(branch 21 4204544 373303296 6301696 375400448
(branch 26 4204544 306194432 71313408 373303296
(hit 24 75)
(branch 28 71313408 104867840 339748864 373303296
(hit 24 73)
(exclude 136)))
(branch 25 6301696 341846016 39856128 375400448
(branch 26 6301696 274737152 73410560 341846016
(hit 24 67)
(branch 28 73410560 73410560 341846016 341846016
(hit 27 9)
(exclude 136)))
(branch 26 39856128 308291584 106964992 375400448
(branch 28 39856128 39856128 308291584 308291584
(hit 24 15)
(exclude 135))
(exclude 149))))
(branch 21 4728832 373827584 6825984 375924736
(branch 25 4728832 340273152 38283264 373827584
(branch 26 4728832 273164288 71837696 340273152
(hit 27 3)
(branch 28 71837696 71837696 340273152 340273152
(hit 24 43)
(exclude 136)))
(branch 26 38283264 306718720 105392128 373827584
(branch 28 38283264 38283264 306718720 306718720
(hit 24 13)
(exclude 148))
(exclude 134)))
(exclude 133)))
(branch 19 4220928 375416832 4745216 375941120
(branch 21 4220928 373319680 6318080 375416832
(branch 25 4220928 339765248 37775360 373319680
(branch 26 4220928 272656384 71329792 339765248
(hit 21 23)
(branch 28 71329792 71329792 339765248 339765248
(hit 21 22)
(exclude 136)))
(branch 26 37775360 306210816 104884224 373319680
(branch 28 37775360 37775360 306210816 306210816
(hit 24 72)
(exclude 141))
(exclude 146)))
(exclude 145))
(exclude 139))))
(branch 11 4202624 375939200 4204672 375941248
(branch 14 4202624 375922816 4219008 375939200
(branch 19 4202624 375398528 4726912 375922816
(branch 21 4202624 373301376 6299776 375398528
(branch 28 4202624 104865920 272638080 373301376
(hit 27 8)
(exclude 117))
(branch 25 6299776 341844096 39854208 375398528
(branch 28 6299776 73408640 274735232 341844096
(hit 24 49)
(exclude 117))
(branch 26 39854208 308289664 106963072 375398528
(branch 28 39854208 39854208 308289664 308289664
(hit 21 38)
(exclude 117))
(exclude 149))))
(branch 21 4726912 373825664 6824064 375922816
(branch 25 4726912 340271232 38281344 373825664
(branch 28 4726912 71835776 273162368 340271232
(hit 24 42)
(exclude 117))
(exclude 115))
(branch 25 6824064 342368384 40378496 375922816
(branch 26 6824064 275259520 73932928 342368384
(branch 28 6824064 6824064 275259520 275259520
(hit 20 36)
(exclude 117))
(exclude 114))
(exclude 115))))
(branch 19 4219008 375414912 4743296 375939200
(branch 21 4219008 373317760 6316160 375414912
(branch 25 4219008 339763328 37773440 373317760
(branch 28 4219008 71327872 272654464 339763328
(hit 21 20)
(exclude 117))
(branch 26 37773440 306208896 104882304 373317760
(branch 28 37773440 37773440 306208896 306208896
(hit 24 54)
(exclude 117))
(exclude 146)))
(exclude 145))
(branch 21 4743296 373842048 6840448 375939200
(branch 25 4743296 340287616 38297728 373842048
(branch 26 4743296 273178752 71852160 340287616
(branch 28 4743296 4743296 273178752 273178752
(hit 21 95)
(exclude 117))
(exclude 120))
(exclude 115))
(exclude 145))))
(branch 14 4204672 375924864 4221056 375941248
(branch 19 4204672 375400576 4728960 375924864
(branch 21 4204672 373303424 6301824 375400576
(branch 26 4204672 306194560 71313536 373303424
(branch 28 4204672 37759104 272640128 306194560
(hit 24 12)
(exclude 117))
(exclude 111))
(branch 25 6301824 341846144 39856256 375400576
(branch 26 6301824 274737280 73410688 341846144
(branch 28 6301824 6301824 274737280 274737280
(hit 21 91)
(exclude 117))
(exclude 111))
(exclude 110)))
(branch 21 4728960 373827712 6826112 375924864
(branch 25 4728960 340273280 38283392 373827712
(branch 26 4728960 273164416 71837824 340273280
(branch 28 4728960 4728960 273164416 273164416
(hit 21 90)
(exclude 117))
(exclude 111))
(exclude 115))
(exclude 133)))
(branch 19 4221056 375416960 4745344 375941248
(branch 21 4221056 373319808 6318208 375416960
(branch 25 4221056 339765376 37775488 373319808
(branch 26 4221056 272656512 71329920 339765376
(branch 28 4221056 4221056 272656512 272656512
(hit 20 18)
(exclude 117))
(exclude 111))
(exclude 106))
(exclude 145))
(exclude 139)))))
(branch 7 4333568 339896320 4333696 339896448
(branch 11 4333568 339894272 4335616 339896320
(hit 20 99)
(branch 26 4335616 272787456 71444480 339896320
(hit 21 23)
(branch 28 71444480 71460864 339879936 339896320
(hit 21 22)
(exclude 136))))
(branch 11 4333696 339894400 4335744 339896448
(branch 28 4333696 71458944 272769152 339894400
(hit 21 20)
(exclude 117))
(branch 26 4335744 272787584 71444608 339896448
(branch 28 4335744 4352128 272771200 272787584
(hit 20 18)
(exclude 117))
(exclude 111)))))
(branch 17 4203520 308814976 4334592 272770176
(branch 7 4203520 308814848 4203648 308814976
(branch 19 4203520 308290560 4727808 308814848
(hit 20 81)
(branch 25 4727808 275260416 38282240 308814848
(hit 21 41)
(branch 28 38282240 40379392 306717696 308814848
(hit 21 40)
(exclude 148))))
(branch 19 4203648 308290688 4727936 308814976
(branch 28 4203648 39855232 272639104 308290688
(hit 21 38)
(exclude 117))
(branch 25 4727936 275260544 38282368 308814976
(branch 28 4727936 6825088 273163392 275260544
(hit 20 36)
(exclude 117))
(exclude 115))))
(branch 7 4334592 272770048 4334720 272770176
(hit 19 82)
(branch 28 4334720 4334720 272770176 272770176
(hit 19 19)
(exclude 117)))))
(branch 10 20979712 23750784 20980736 23733376
(branch 17 20979712 23619712 21110784 21129344
(branch 11 20979712 23617664 20981760 23619712
(branch 14 20979712 23601280 20996096 23617664
(hit 20 115)
(branch 21 20996096 21520512 23093248 23617664
(hit 21 95)
(exclude 145)))
(branch 14 20981760 23603328 20998144 23619712
(branch 19 20981760 23079040 21506048 23603328
(hit 21 91)
(branch 21 21506048 21506176 23603200 23603328
(hit 21 90)
(exclude 133)))
(branch 19 20998144 23095424 21522432 23619712
(branch 21 20998144 20998272 23095296 23095424
(hit 20 93)
(exclude 145))
(exclude 139))))
(branch 7 21110784 21129216 21110912 21129344
(hit 17 114)
(branch 14 21110912 21112960 21127296 21129344
(hit 17 100)
(exclude 118))))
(branch 17 20980736 23602304 21111808 21111936
(branch 7 20980736 23602176 20980864 23602304
(hit 17 92)
(branch 21 20980864 21505152 23078016 23602304
(hit 17 82)
(exclude 99)))
(branch 7 21111808 21111808 21111936 21111936
(hit 16 92)
(exclude 96)))))))
(branch 12 8 393635432 4104 125179496
(branch 20 8 392586856 1048584 118908520
(branch 24 8 375809640 16777224 23488104
(branch 5 8 375809608 40 373704296
(branch 9 8 375809096 520 342246984
(branch 6 8 375809032 72 371598408
(branch 10 8 375808008 1032 308683784
(branch 17 8 375676936 131080 340156424
(branch 18 8 375414792 262152 304373768
(branch 13 8 375406600 8200 375414792
(branch 21 8 373309448 2097160 375406600
(hit 20 27)
(branch 22 2097160 371212296 6291464 375406600
(hit 21 5)
(branch 25 6291464 341852168 39845896 375406600
(hit 20 25)
(branch 26 39845896 308297736 106954760 375406600
(hit 21 4)
(exclude 149)))))
(branch 14 8200 375398408 24584 375414792
(branch 21 8200 373301256 2105352 375398408
(hit 21 3)
(branch 22 2105352 371204104 6299656 375398408
(hit 20 3)
(branch 25 6299656 341843976 39854088 375398408
(hit 21 1)
(branch 26 39854088 308289544 106962952 375398408
(hit 20 1)
(exclude 149)))))
(branch 21 24584 373317640 2121736 375414792
(branch 25 24584 339763208 33579016 373317640
(hit 20 24)
(branch 26 33579016 306208776 100687880 373317640
(hit 21 2)
(exclude 146)))
(branch 22 2121736 371220488 6316040 375414792
(branch 25 2121736 337666056 35676168 371220488
(hit 21 0)
(branch 26 35676168 304111624 102785032 371220488
(hit 20 0)
(exclude 146)))
(exclude 145)))))
(branch 13 262152 304365576 270344 304373768
(hit 17 42)
(branch 28 270344 35938312 268705800 304373768
(hit 17 28)
(exclude 37))))
(branch 18 131080 339894280 393224 268853256
(branch 14 131080 339877896 147464 339894280
(hit 17 18)
(branch 28 147464 71458824 268582920 339894280
(hit 17 4)
(exclude 38)))
(branch 13 393224 268845064 401416 268853256
(branch 14 393224 268828680 409608 268845064
(hit 10 18)
(branch 28 409608 409608 268845064 268845064
(hit 10 4)
(exclude 38)))
(branch 14 401416 268836872 417800 268853256
(branch 28 401416 401416 268836872 268836872
(hit 10 28)
(exclude 37))
(exclude 142)))))
(branch 17 1032 308552712 132104 273032200
(branch 18 1032 308290568 263176 304358408
(branch 21 1032 306193416 2098184 308290568
(hit 17 36)
(branch 28 2098184 39855112 270533640 308290568
(hit 17 26)
(exclude 31)))
(branch 13 263176 304350216 271368 304358408
(branch 21 263176 302253064 2360328 304350216
(hit 13 27)
(branch 28 2360328 35914760 270795784 304350216
(hit 13 37)
(exclude 31)))
(branch 21 271368 302261256 2368520 304358408
(branch 28 271368 33825800 268706824 302261256
(hit 13 43)
(exclude 37))
(exclude 130))))
(branch 18 132104 272770056 394248 268837896
(branch 13 132104 272761864 140296 272770056
(hit 13 1)
(branch 22 140296 268575752 4334600 272770056
(hit 13 24)
(branch 28 4334600 4334600 272770056 272770056
(hit 16 5)
(exclude 28))))
(branch 13 394248 268829704 402440 268837896
(hit 10 42)
(branch 28 402440 402440 268837896 268837896
(hit 10 28)
(exclude 37))))))
(branch 17 72 371467336 131144 335946824
(branch 26 72 304358472 67108936 371204168
(branch 10 72 304357448 1096 304358472
(branch 13 72 304349256 8264 304357448
(branch 25 72 270794824 33554504 304349256
(hit 13 25)
(branch 28 33554504 35913800 301989960 304349256
(hit 13 31)
(exclude 20)))
(branch 18 8264 304095304 270408 304357448
(branch 25 8264 270540872 33562696 304095304
(hit 17 30)
(branch 28 33562696 35659848 301998152 304095304
(hit 17 24)
(exclude 20)))
(branch 25 270408 270803016 33824840 304357448
(branch 28 270408 2367560 268705864 270803016
(hit 13 42)
(exclude 37))
(exclude 83))))
(branch 13 1096 304350280 9288 304358472
(branch 21 1096 302253128 2098248 304350280
(branch 25 1096 268698696 33555528 302253128
(hit 10 30)
(branch 28 33555528 33817672 301990984 302253128
(hit 10 24)
(exclude 20)))
(branch 25 2098248 270795848 35652680 304350280
(branch 28 2098248 2360392 270533704 270795848
(hit 10 26)
(exclude 31))
(exclude 73)))
(branch 18 9288 304096328 271432 304358472
(branch 21 9288 301999176 2106440 304096328
(branch 25 9288 268444744 33563720 301999176
(hit 13 24)
(branch 28 33563720 33563720 301999176 301999176
(hit 13 30)
(exclude 20)))
(branch 25 2106440 270541896 35660872 304096328
(branch 28 2106440 2106440 270541896 270541896
(hit 13 36)
(exclude 31))
(exclude 73)))
(branch 21 271432 302261320 2368584 304358472
(branch 25 271432 268706888 33825864 302261320
(branch 28 271432 271432 268706888 268706888
(hit 10 28)
(exclude 37))
(exclude 83))
(exclude 130)))))
(branch 25 67108936 337649736 100663368 371204168
(hit 17 30)
(branch 28 100663368 102768712 369098824 371204168
(hit 17 24)
(exclude 20))))
(branch 26 131144 268837960 67240008 335683656
(branch 13 131144 268829768 139336 268837960
(hit 10 42)
(branch 18 139336 268575816 401480 268837960
(hit 13 24)
(branch 28 401480 402504 268836936 268837960
(hit 10 28)
(exclude 37))))
(branch 13 67240008 335675464 67248200 335683656
(hit 13 3)
(branch 28 67248200 67248200 335683656 335683656
(hit 16 4)
(exclude 17))))))
(branch 10 520 342245960 1544 275121736
(branch 22 520 338051656 4194824 341983752
(branch 14 520 338035272 16904 338051592
(branch 21 520 335938120 2097672 337904200
(branch 18 520 335675976 262664 268829256
(hit 13 3)
(hit 11 5))
(branch 26 2097672 270795336 69206536 337642056
(hit 13 25)
(branch 6 69206536 337641992 69206600 337642056
(hit 17 12)
(branch 28 69206600 69206600 337642056 337642056
(hit 16 2)
(exclude 14)))))
(branch 17 16904 337920520 147976 335954440
(branch 18 16904 337658376 279048 270811656
(hit 17 12)
(branch 21 279048 268714504 2376200 270811656
(hit 13 0)
(branch 28 2376200 2376200 270811656 270811656
(hit 16 3)
(exclude 23))))
(branch 18 147976 335692296 410120 268845576
(branch 28 147976 67256840 268583432 335692296
(hit 13 19)
(exclude 38))
(branch 28 410120 410120 268845576 268845576
(hit 10 4)
(exclude 38)))))
(branch 17 4194824 341852680 4325896 339886600
(branch 28 4194824 73417224 272630280 341852680
(hit 17 2)
(exclude 26))
(branch 14 4325896 339870216 4342280 339886600
(branch 28 4325896 71434760 272761352 339870216
(hit 13 13)
(exclude 26))
(exclude 127))))
(branch 22 1544 270927432 4195848 274859528
(branch 17 1544 270796360 132616 268830280
(branch 21 1544 268699208 2098696 270796360
(hit 10 36)
(branch 28 2098696 2360904 270534152 270796360
(hit 10 26)
(exclude 31)))
(branch 18 132616 268568136 394760 268830280
(hit 11 3)
(exclude 123)))
(branch 21 4195848 272762376 6293000 274728456
(branch 28 4195848 4326920 272631304 272762376
(hit 10 2)
(exclude 26))
(exclude 124)))))
(branch 6 40 373704232 104 369493608
(branch 26 40 306595368 67108904 373441064
(branch 25 40 273040936 33554472 306463784
(branch 14 40 273024552 16424 273039912
(branch 18 40 272762408 262184 268830248
(branch 9 40 272761896 552 272762408
(hit 13 1)
(branch 22 552 268568104 4194856 272762408
(hit 10 12)
(branch 28 4194856 4326952 272630312 272762408
(hit 10 2)
(exclude 26))))
(branch 9 262184 268829736 262696 268830248
(hit 11 4)
(branch 10 262696 268829224 263720 268830248
(hit 10 18)
(branch 17 263720 268699176 394792 268830248
(hit 11 2)
(exclude 123)))))
(branch 22 16424 268845608 4210728 272777768
(branch 17 16424 268714536 147496 268845608
(hit 13 0)
(branch 28 147496 410152 268582952 268845608
(hit 10 4)
(exclude 38)))
(branch 9 4210728 272777256 4211240 272777768
(branch 17 4210728 272646184 4341800 272777256
(hit 17 6)
(branch 28 4341800 4341800 272777256 272777256
(hit 13 18)
(exclude 38)))
(branch 17 4211240 272646696 4342312 272777768
(branch 28 4211240 4211240 272646696 272646696
(hit 13 12)
(exclude 26))
(exclude 127)))))
(branch 10 33554472 306462760 33555496 306447400
(branch 18 33554472 306200616 33816616 302268456
(hit 17 6)
(branch 14 33816616 302252072 33833000 302268456
(hit 13 27)
(branch 28 33833000 33833000 302268456 302268456
(hit 16 1)
(exclude 8))))
(branch 22 33555496 302253096 37749800 306185256
(hit 13 27)
(branch 28 37749800 37749800 306185256 306185256
(hit 16 0)
(exclude 6)))))
(branch 25 67108904 339886632 100663336 373309480
(branch 9 67108904 339886120 67109416 339886632
(branch 14 67108904 339869736 67125288 339886120
(branch 28 67108904 71434280 335544360 339869736
(hit 13 7)
(exclude 11))
(branch 17 67125288 339755048 67256360 339886120
(branch 28 67125288 71319592 335560744 339755048
(hit 17 0)
(exclude 11))
(exclude 65)))
(branch 14 67109416 339870248 67125800 339886632
(branch 22 67109416 335675944 71303720 339870248
(branch 28 67109416 67240488 335544872 335675944
(hit 10 0)
(exclude 11))
(exclude 53))
(branch 17 67125800 339755560 67256872 339886632
(branch 22 67125800 335561256 71320104 339755560
(branch 28 67125800 67125800 335561256 335561256
(hit 13 6)
(exclude 11))
(exclude 53))
(exclude 65))))
(branch 28 100663336 104874024 369098792 373309480
(hit 17 0)
(exclude 11))))
(branch 25 104 335939176 33554536 369362024
(branch 26 104 268830312 67108968 335676008
(branch 9 104 268829800 616 268830312
(branch 17 104 268698728 131176 268829800
(hit 10 30)
(branch 18 131176 268567656 393320 268829800
(hit 11 1)
(exclude 46)))
(branch 10 616 268829288 1640 268830312
(branch 17 616 268698216 131688 268829288
(hit 11 0)
(branch 18 131688 268567144 393832 268829288
(hit 10 6)
(exclude 46)))
(exclude 39)))
(branch 28 67108968 67240552 335544424 335676008
(hit 10 0)
(exclude 11)))
(branch 26 33554536 302253160 100663400 369098856
(branch 28 33554536 33817704 301989992 302253160
(hit 10 24)
(exclude 20))
(exclude 47)))))
(branch 13 16777224 23479912 16785416 23487560
(branch 6 16777224 23479848 16777288 19269224
(branch 21 16777224 21382696 18874376 23348744
(branch 10 16777224 21381672 16778248 21366312
(branch 18 16777224 21119528 17039368 17187368
(branch 9 16777224 21119016 16777736 21119528
(hit 13 18)
(branch 14 16777736 21103144 16794120 21119528
(hit 10 22)
(branch 17 16794120 20988456 16925192 21119528
(hit 13 12)
(branch 22 16925192 16925224 21119496 21119528
(hit 10 16)
(exclude 127)))))
(branch 9 17039368 17186856 17039880 17187368
(hit 11 18)
(exclude 25)))
(branch 18 16778248 21104168 17040392 17172008
(branch 17 16778248 20973096 16909320 21104168
(hit 11 12)
(exclude 30))
(branch 9 17040392 17171496 17040904 17172008
(branch 17 17040392 17040424 17171464 17171496
(hit 12 40)
(exclude 30))
(exclude 25))))
(branch 22 18874376 19154440 23068680 23086600
(branch 10 18874376 19153416 18875400 19138056
(branch 9 18874376 19152904 18874888 19153416
(hit 16 43)
(branch 18 18874888 18891272 19137032 19153416
(hit 16 13)
(exclude 25)))
(branch 9 18875400 19137544 18875912 19138056
(hit 10 46)
(branch 18 18875912 18875912 19138056 19138056
(hit 10 72)
(exclude 25))))
(branch 10 23068680 23085576 23069704 23070216
(branch 9 23068680 23085064 23069192 23085576
(hit 19 29)
(branch 14 23069192 23069192 23085576 23085576
(hit 13 75)
(exclude 24)))
(branch 9 23069704 23069704 23070216 23070216
(hit 13 81)
(exclude 124)))))
(branch 21 16777288 17172072 18874440 19138120
(branch 5 16777288 17172040 16777320 17172072
(branch 9 16777288 17171528 16777800 17172040
(branch 10 16777288 17170504 16778312 17171528
(hit 11 42)
(branch 17 16778312 17040456 16909384 17171528
(hit 10 40)
(exclude 30)))
(branch 10 16777800 17171016 16778824 17172040
(branch 18 16777800 16908872 17039944 17171016
(hit 12 16)
(exclude 25))
(branch 17 16778824 17040968 16909896 17172040
(branch 18 16778824 16778824 17040968 17040968
(hit 11 36)
(exclude 25))
(exclude 30))))
(branch 9 16777320 17171560 16777832 17172072
(branch 10 16777320 17170536 16778344 17171560
(branch 17 16777320 17039464 16908392 17170536
(hit 12 25)
(branch 18 16908392 16908392 17170536 17170536
(hit 12 1)
(exclude 46)))
(branch 17 16778344 17040488 16909416 17171560
(branch 18 16778344 16778344 17040488 17040488
(hit 12 24)
(exclude 1))
(exclude 30)))
(branch 10 16777832 17171048 16778856 17172072
(branch 17 16777832 17039976 16908904 17171048
(branch 18 16777832 16777832 17039976 17039976
(hit 12 0)
(exclude 25))
(exclude 0))
(exclude 39))))
(branch 9 18874440 19137608 18874952 19138120
(hit 10 46)
(branch 18 18874952 18875976 19137096 19138120
(hit 11 36)
(exclude 25)))))
(branch 14 16785416 23471176 16801800 23486472
(branch 22 16785416 19276872 20979720 23208968
(branch 17 16785416 19145800 16916488 17179720
(branch 10 16785416 19144776 16786440 19145800
(hit 13 42)
(branch 18 16786440 18883656 17048584 19145800
(hit 13 36)
(branch 21 17048584 17048648 19145736 19145800
(hit 10 40)
(exclude 130))))
(branch 10 16916488 17178696 16917512 17179720
(hit 11 42)
(exclude 30)))
(branch 17 20979720 23077896 21110792 21111816
(branch 10 20979720 23076872 20980744 23077896
(hit 19 5)
(branch 21 20980744 20980744 23077896 23077896
(hit 16 37)
(exclude 29)))
(branch 10 21110792 21110792 21111816 21111816
(hit 16 19)
(exclude 30))))
(branch 17 16801800 23355400 16932872 21389320
(branch 18 16801800 23093256 17063944 19161096
(branch 21 16801800 20996104 18898952 23093256
(hit 19 27)
(branch 22 18898952 18898952 23093256 23093256
(hit 19 3)
(exclude 145)))
(branch 21 17063944 17063944 19161096 19161096
(hit 13 105)
(exclude 36)))
(branch 18 16932872 21127176 17195016 17195016
(branch 22 16932872 16932872 21127176 21127176
(hit 13 99)
(exclude 34))
(exclude 142))))))
(branch 25 1048584 85354088 34603016 101999720
(branch 26 1048584 18245224 68157448 68313704
(branch 13 1048584 18237032 1056776 18244680
(branch 14 1048584 18220648 1064968 18235944
(branch 5 1048584 18220616 1048616 18220648
(branch 6 1048584 18220552 1048648 18220616
(branch 9 1048584 18220040 1049096 18220552
(branch 10 1048584 18219016 1049608 18220040
(hit 10 96)
(branch 17 1049608 18088968 1180680 18220040
(hit 11 46)
(branch 24 1180680 1442824 17957896 18220040
(hit 11 43)
(exclude 30))))
(branch 10 1049096 18219528 1050120 18220552
(branch 18 1049096 17957384 1311240 18219528
(hit 11 22)
(branch 24 1311240 1442312 18088456 18219528
(hit 11 19)
(exclude 25)))
(branch 17 1050120 18089480 1181192 18220552
(branch 18 1050120 17827336 1312264 18089480
(hit 12 73)
(branch 24 1312264 1312264 18089480 18089480
(hit 12 27)
(exclude 25)))
(branch 18 1181192 17958408 1443336 18220552
(branch 24 1181192 1181192 17958408 17958408
(hit 12 3)
(exclude 30))
(exclude 123)))))
(branch 9 1048648 18220104 1049160 18220616
(branch 10 1048648 18219080 1049672 18220104
(branch 17 1048648 18088008 1179720 18219080
(hit 11 44)
(exclude 19))
(branch 17 1049672 18089032 1180744 18220104
(branch 24 1049672 1311816 17826888 18089032
(hit 10 34)
(exclude 72))
(exclude 19)))
(branch 10 1049160 18219592 1050184 18220616
(branch 17 1049160 18088520 1180232 18219592
(branch 18 1049160 17826376 1311304 18088520
(hit 15 2)
(branch 24 1311304 1311304 18088520 18088520
(hit 12 34)
(exclude 25)))
(exclude 19))
(branch 17 1050184 18089544 1181256 18220616
(branch 18 1050184 17827400 1312328 18089544
(branch 24 1050184 1050184 17827400 17827400
(hit 12 26)
(exclude 72))
(exclude 12))
(exclude 19)))))
(branch 6 1048616 18220584 1048680 18220648
(branch 9 1048616 18220072 1049128 18220584
(branch 10 1048616 18219048 1049640 18220072
(branch 18 1048616 17956904 1310760 18219048
(hit 11 20)
(exclude 10))
(branch 17 1049640 18089000 1180712 18220072
(branch 18 1049640 17826856 1311784 18089000
(hit 15 0)
(exclude 10))
(branch 18 1180712 17957928 1442856 18220072
(branch 24 1180712 1180712 17957928 17957928
(hit 12 10)
(exclude 30))
(exclude 10))))
(branch 10 1049128 18219560 1050152 18220584
(branch 18 1049128 17957416 1311272 18219560
(branch 24 1049128 1180200 17826344 17957416
(hit 10 10)
(exclude 52))
(exclude 10))
(branch 17 1050152 18089512 1181224 18220584
(branch 18 1050152 17827368 1312296 18089512
(branch 24 1050152 1050152 17827368 17827368
(hit 12 2)
(exclude 52))
(exclude 10))
(exclude 3))))
(branch 9 1048680 18220136 1049192 18220648
(branch 10 1048680 18219112 1049704 18220136
(branch 17 1048680 18088040 1179752 18219112
(branch 18 1048680 17825896 1310824 18088040
(hit 12 49)
(exclude 10))
(exclude 19))
(branch 17 1049704 18089064 1180776 18220136
(branch 18 1049704 17826920 1311848 18089064
(branch 24 1049704 1049704 17826920 17826920
(hit 11 30)
(exclude 72))
(exclude 10))
(exclude 19)))
(branch 10 1049192 18219624 1050216 18220648
(branch 17 1049192 18088552 1180264 18219624
(branch 18 1049192 17826408 1311336 18088552
(branch 24 1049192 1049192 17826408 17826408
(hit 11 6)
(exclude 52))
(exclude 10))
(exclude 19))
(exclude 39)))))
(branch 5 1064968 18235912 1065000 18235944
(branch 9 1064968 18235400 1065480 18235912
(hit 10 102)
(branch 18 1065480 17973768 1327624 18235912
(hit 11 22)
(branch 24 1327624 1458696 18104840 18235912
(hit 11 19)
(exclude 25))))
(branch 9 1065000 18235432 1065512 18235944
(branch 18 1065000 17973288 1327144 18235432
(hit 11 20)
(exclude 10))
(branch 18 1065512 17973800 1327656 18235944
(branch 24 1065512 1196584 17842728 17973800
(hit 10 10)
(exclude 52))
(exclude 10)))))
(branch 14 1056776 18228296 1073160 18243592
(branch 6 1056776 18228232 1056840 18228296
(branch 10 1056776 18227208 1057800 18228232
(hit 10 96)
(branch 17 1057800 18097160 1188872 18228232
(hit 11 46)
(branch 24 1188872 1451016 17966088 18228232
(hit 11 43)
(exclude 30))))
(branch 10 1056840 18227272 1057864 18228296
(branch 17 1056840 18096200 1187912 18227272
(hit 11 44)
(exclude 19))
(branch 17 1057864 18097224 1188936 18228296
(branch 24 1057864 1320008 17835080 18097224
(hit 10 34)
(exclude 72))
(exclude 19))))
(branch 17 1073160 18112520 1204232 18243592
(hit 13 105)
(branch 18 1204232 17981448 1466376 18243592
(hit 13 99)
(exclude 142)))))
(branch 13 68157448 68305512 68165640 68313160
(branch 6 68157448 68305448 68157512 68289128
(branch 5 68157448 68305416 68157480 68305448
(hit 13 19)
(branch 14 68157480 68289064 68173864 68305448
(hit 10 20)
(branch 17 68173864 68174376 68304936 68305448
(hit 13 6)
(exclude 65))))
(branch 17 68157512 68158056 68288584 68289128
(hit 11 6)
(exclude 19)))
(branch 6 68165640 68313096 68165704 68296776
(branch 14 68165640 68296712 68182024 68313096
(hit 16 18)
(branch 17 68182024 68182024 68313096 68313096
(hit 19 25)
(exclude 33)))
(branch 17 68165704 68165704 68296776 68296776
(hit 16 31)
(exclude 19)))))
(branch 26 34603016 34890856 101711880 101736552
(branch 14 34603016 34874472 34619400 34889768
(branch 5 34603016 34874440 34603048 34866280
(branch 6 34603016 34874376 34603080 34874440
(hit 13 43)
(branch 13 34603080 34866248 34611272 34874440
(hit 10 44)
(branch 18 34611272 34612296 34873416 34874440
(hit 13 30)
(exclude 83))))
(branch 18 34603048 34604136 34865192 34866280
(hit 11 30)
(exclude 10)))
(branch 5 34619400 34889736 34619432 34881576
(branch 13 34619400 34881544 34627592 34889736
(hit 16 42)
(branch 18 34627592 34627592 34889736 34889736
(hit 19 1)
(exclude 35)))
(branch 18 34619432 34619432 34881576 34881576
(hit 16 7)
(exclude 10))))
(branch 5 101711880 101736520 101711912 101728360
(branch 6 101711880 101736456 101711944 101720136
(branch 13 101711880 101728264 101720072 101736456
(hit 19 28)
(branch 14 101720072 101720072 101736456 101736456
(hit 19 4)
(exclude 146)))
(branch 13 101711944 101711944 101720136 101720136
(hit 13 57)
(exclude 18)))
(branch 6 101711912 101728296 101711976 101711976
(branch 14 101711912 101711912 101728296 101728296
(hit 13 51)
(exclude 9))
(exclude 47))))))
(branch 21 4104 123082344 2101256 123999816
(branch 26 4104 55973480 67112968 106041960
(branch 22 4104 51779176 4198408 54662696
(branch 25 4104 18224744 33558536 34870376
(branch 5 4104 18224712 4136 18224744
(branch 6 4104 18224648 4168 18224712
(branch 9 4104 18224136 4616 18224648
(branch 10 4104 18223112 5128 18224136
(branch 17 4104 18092040 135176 18223112
(hit 12 113)
(branch 18 135176 17960968 397320 18223112
(hit 12 112)
(branch 20 397320 17174536 1445896 18223112
(hit 12 97)
(branch 24 1445896 1445896 18223112 18223112
(hit 12 96)
(exclude 32)))))
(branch 17 5128 18093064 136200 18224136
(branch 18 5128 17830920 267272 18093064
(hit 12 89)
(branch 20 267272 17044488 1315848 18093064
(hit 11 40)
(exclude 128)))
(branch 18 136200 17961992 398344 18224136
(branch 24 136200 1184776 16913416 17961992
(hit 15 5)
(exclude 30))
(branch 20 398344 17175560 1446920 18224136
(branch 24 398344 398344 17175560 17175560
(hit 12 29)
(exclude 30))
(exclude 128)))))
(branch 10 4616 18223624 5640 18224648
(branch 17 4616 18092552 135688 18223624
(branch 18 4616 17830408 266760 18092552
(hit 12 88)
(branch 24 266760 1315336 17043976 18092552
(hit 15 3)
(exclude 25)))
(branch 18 135688 17961480 397832 18223624
(branch 20 135688 16912904 1184264 17961480
(hit 11 16)
(exclude 125))
(branch 20 397832 17175048 1446408 18223624
(branch 24 397832 397832 17175048 17175048
(hit 12 5)
(exclude 25))
(exclude 125))))
(branch 17 5640 18093576 136712 18224648
(branch 18 5640 17831432 267784 18093576
(branch 20 5640 16782856 1054216 17831432
(hit 10 72)
(branch 24 1054216 1054216 17831432 17831432
(hit 12 72)
(exclude 21)))
(branch 20 267784 17045000 1316360 18093576
(branch 24 267784 267784 17045000 17045000
(hit 11 37)
(exclude 25))
(exclude 128)))
(branch 18 136712 17962504 398856 18224648
(branch 20 136712 16913928 1185288 17962504
(branch 24 136712 136712 16913928 16913928
(hit 11 13)
(exclude 30))
(exclude 125))
(exclude 123)))))
(branch 9 4168 18224200 4680 18224712
(branch 10 4168 18223176 5192 18224200
(branch 17 4168 18092104 135240 18223176
(branch 18 4168 17829960 266312 18092104
(hit 12 65)
(branch 24 266312 1314888 17043528 18092104
(hit 11 34)
(exclude 81)))
(branch 18 135240 17961032 397384 18223176
(branch 20 135240 16912456 1183816 17961032
(hit 15 4)
(exclude 19))
(branch 20 397384 17174600 1445960 18223176
(branch 24 397384 397384 17174600 17174600
(hit 12 28)
(exclude 81))
(exclude 19))))
(branch 17 5192 18093128 136264 18224200
(branch 18 5192 17830984 267336 18093128
(branch 20 5192 16782408 1053768 17830984
(hit 11 38)
(branch 24 1053768 1053768 17830984 17830984
(hit 11 32)
(exclude 72)))
(branch 20 267336 17044552 1315912 18093128
(branch 24 267336 267336 17044552 17044552
(hit 10 32)
(exclude 81))
(exclude 128)))
(branch 18 136264 17962056 398408 18224200
(branch 20 136264 16913480 1184840 17962056
(branch 24 136264 136264 16913480 16913480
(hit 12 32)
(exclude 30))
(exclude 19))
(exclude 15))))
(exclude 13)))
(branch 6 4136 18224680 4200 18224744
(branch 9 4136 18224168 4648 18224680
(branch 10 4136 18223144 5160 18224168
(branch 17 4136 18092072 135208 18223144
(branch 18 4136 17829928 266280 18092072
(hit 12 64)
(branch 20 266280 17043496 1314856 18092072
(hit 15 1)
(exclude 10)))
(branch 18 135208 17961000 397352 18223144
(branch 24 135208 1183784 16912424 17961000
(hit 11 10)
(exclude 63))
(branch 20 397352 17174568 1445928 18223144
(branch 24 397352 397352 17174568 17174568
(hit 12 4)
(exclude 63))
(exclude 10))))
(exclude 5))
(branch 10 4648 18223656 5672 18224680
(branch 17 4648 18092584 135720 18223656
(branch 18 4648 17830440 266792 18092584
(branch 20 4648 16781864 1053224 17830440
(hit 11 14)
(branch 24 1053224 1053224 17830440 17830440
(hit 11 8)
(exclude 52)))
(branch 20 266792 17044008 1315368 18092584
(branch 24 266792 266792 17044008 17044008
(hit 12 8)
(exclude 25))
(exclude 10)))
(branch 18 135720 17961512 397864 18223656
(branch 20 135720 16912936 1184296 17961512
(branch 24 135720 135720 16912936 16912936
(hit 10 8)
(exclude 63))
(exclude 125))
(exclude 4)))
(exclude 5)))
(branch 9 4200 18224232 4712 18224744
(branch 10 4200 18223208 5224 18224232
(branch 17 4200 18092136 135272 18223208
(branch 18 4200 17829992 266344 18092136
(branch 20 4200 16781416 1052776 17829992
(hit 12 48)
(branch 24 1052776 1052776 17829992 17829992
(hit 10 48)
(exclude 2)))
(branch 20 266344 17043560 1314920 18092136
(branch 24 266344 266344 17043560 17043560
(hit 11 31)
(exclude 81))
(exclude 10)))
(branch 18 135272 17961064 397416 18223208
(branch 20 135272 16912488 1183848 17961064
(branch 24 135272 135272 16912488 16912488
(hit 11 7)
(exclude 63))
(exclude 19))
(exclude 46)))
(exclude 5))
(exclude 13))))
(branch 5 33558536 34870344 33558568 34870376
(branch 10 33558536 34869320 33559560 34870344
(hit 11 34)
(branch 18 33559560 34608200 33821704 34870344
(hit 11 32)
(branch 20 33821704 33821768 34870280 34870344
(hit 10 38)
(exclude 128))))
(branch 10 33558568 34869352 33559592 34870376
(branch 18 33558568 34607208 33820712 34869352
(hit 10 48)
(branch 20 33820712 33820776 34869288 34869352
(hit 11 31)
(exclude 10)))
(exclude 5))))
(branch 25 4198408 21108264 37752840 37753896
(branch 5 4198408 21108232 4198440 21108264
(branch 10 4198408 21107208 4199432 21108232
(hit 11 16)
(branch 17 4199432 20977160 4330504 21108232
(hit 10 78)
(branch 24 4330504 4331016 21107720 21108232
(hit 11 13)
(exclude 30))))
(branch 10 4198440 21107240 4199464 21108264
(branch 17 4198440 20976168 4329512 21107240
(hit 11 14)
(branch 24 4329512 4330024 21106728 21107240
(hit 10 8)
(exclude 63)))
(exclude 5)))
(branch 5 37752840 37753864 37752872 37753896
(hit 16 36)
(branch 10 37752872 37752872 37753896 37753896
(hit 16 6)
(exclude 5)))))
(branch 22 67112968 101847656 71307272 104993320
(branch 25 67112968 68293224 100667400 101716072
(branch 6 67112968 68293160 67113032 68293224
(branch 9 67112968 68292648 67113480 68293160
(hit 11 10)
(branch 17 67113480 68162088 67244552 68293160
(hit 11 8)
(branch 20 67244552 67244584 68293128 68293160
(hit 10 14)
(exclude 125))))
(branch 9 67113032 68292712 67113544 68293224
(branch 17 67113032 68161640 67244104 68292712
(hit 10 54)
(branch 20 67244104 67244136 68292680 68292712
(hit 11 7)
(exclude 19)))
(exclude 13)))
(branch 5 100667400 101716040 100667432 101716072
(hit 13 57)
(branch 6 100667432 101716008 100667496 101716072
(hit 13 51)
(exclude 47))))
(branch 25 71307272 71438888 104861704 104861736
(branch 5 71307272 71438856 71307304 71438888
(hit 13 13)
(branch 9 71307304 71438376 71307816 71438888
(hit 13 7)
(exclude 53)))
(branch 5 104861704 104861704 104861736 104861736
(hit 19 26)
(exclude 7)))))
(branch 26 2101256 56890952 69210120 106959432
(branch 22 2101256 52696648 6295560 56628744
(branch 25 2101256 19142216 35655688 35918920
(branch 6 2101256 19142152 2101320 19142216
(branch 9 2101256 19141640 2101768 19142152
(hit 11 40)
(branch 18 2101768 18880008 2363912 19142152
(hit 10 72)
(branch 24 2363912 2364936 19141128 19142152
(hit 11 37)
(exclude 25))))
(branch 9 2101320 19141704 2101832 19142216
(branch 18 2101320 18879560 2363464 19141704
(hit 11 38)
(branch 24 2363464 2364488 19140680 19141704
(hit 10 32)
(exclude 81)))
(exclude 13)))
(branch 6 35655688 35918856 35655752 35918920
(hit 13 37)
(branch 10 35655752 35917896 35656776 35918920
(hit 13 31)
(exclude 73))))
(branch 25 6295560 23074312 39849992 39851016
(branch 9 6295560 23073800 6296072 23074312
(hit 13 81)
(branch 10 6296072 23073288 6297096 23074312
(hit 13 75)
(exclude 124)))
(branch 10 39849992 39849992 39851016 39851016
(hit 19 0)
(exclude 27))))
(branch 6 69210120 106959368 69210184 102765128
(branch 9 69210120 106958856 69210632 73404936
(branch 22 69210120 102764552 73404424 106958856
(hit 19 2)
(branch 25 73404424 73404424 106958856 106958856
(hit 19 24)
(exclude 149)))
(branch 22 69210632 69210632 73404936 73404936
(hit 16 12)
(exclude 22)))
(branch 9 69210184 102764616 69210696 69210696
(branch 25 69210184 69210184 102764616 102764616
(hit 16 30)
(exclude 16))
(exclude 13)))))))
(branch 3 1073741824 1110059680 1073741832 1109533224
(branch 5 1073741824 1110059648 1073741856 1107954208
(branch 9 1073741824 1110059136 1073742336 1076494976
(branch 17 1073741824 1109928064 1073872896 1073883264
(branch 7 1073741824 1109927936 1073741952 1109928064
(branch 11 1073741824 1109925888 1073743872 1109927936
(hit 25 21)
(branch 13 1073743872 1109919744 1073752064 1109927936
(hit 25 19)
(branch 19 1073752064 1109403648 1074276352 1109927936
(hit 25 15)
(branch 21 1074276352 1107830784 1076373504 1109927936
(hit 25 13)
(exclude 133)))))
(branch 11 1073741952 1109926016 1073744000 1109928064
(branch 13 1073741952 1109917824 1073750144 1109926016
(hit 25 18)
(branch 19 1073750144 1109401728 1074274432 1109926016
(hit 25 9)
(branch 25 1074274432 1076371584 1107828864 1109926016
(hit 25 7)
(exclude 115))))
(branch 13 1073744000 1109919872 1073752192 1109928064
(branch 21 1073744000 1107822720 1075841152 1109919872
(hit 25 3)
(branch 25 1075841152 1076365440 1109395584 1109919872
(hit 25 1)
(exclude 110)))
(branch 19 1073752192 1109403776 1074276480 1109928064
(branch 21 1073752192 1107306624 1075849344 1109403776
(hit 25 12)
(branch 25 1075849344 1075849344 1109403776 1109403776
(hit 25 6)
(exclude 110)))
(branch 21 1074276480 1107830912 1076373632 1109928064
(branch 25 1074276480 1074276480 1107830912 1107830912
(hit 25 0)
(exclude 115))
(exclude 133))))))
(hit 22 18))
(branch 17 1073742336 1076363904 1073873408 1073873536
(hit 22 12)
(hit 18 16)))
(branch 9 1073741856 1107953696 1073742368 1074397728
(branch 17 1073741856 1107822624 1073872928 1073874976
(hit 22 6)
(hit 18 10))
(branch 17 1073742368 1074266656 1073873440 1073873440
(hit 18 8)
(hit 14 0))))
(branch 5 1073741832 1109533192 1073741864 1107427880
(branch 9 1073741832 1109532680 1073742344 1075970568
(branch 17 1073741832 1109401608 1073872904 1073881096
(hit 22 0)
(hit 18 4))
(branch 17 1073742344 1075839496 1073873416 1073873416
(hit 18 2)
(hit 14 0)))
(branch 25 1073741864 1073873448 1107296296 1107296296
(hit 14 0)
(hit 18 0)))))
(branch 30 536870912 608980168 1610612736 1611139208
(branch 3 536870912 608980160 536870920 608453704
(branch 6 536870912 608980096 536870976 604769344
(branch 10 536870912 608979072 536871936 541852800
(branch 18 536870912 608716928 537133056 537151616
(branch 7 536870912 608716800 536871040 608716928
(branch 11 536870912 608714752 536872960 608716800
(hit 25 45)
(branch 14 536872960 608700416 536889344 608716800
(hit 25 43)
(branch 19 536889344 608192512 537413632 608716800
(hit 25 39)
(branch 22 537413632 604522496 541607936 608716800
(hit 25 37)
(exclude 139)))))
(branch 11 536871040 608714880 536873088 608716928
(branch 14 536871040 608698496 536887424 608714880
(hit 25 42)
(branch 19 536887424 608190592 537411712 608714880
(hit 25 33)
(branch 26 537411712 541606016 604520576 608714880
(hit 25 31)
(exclude 120))))
(branch 14 536873088 608700544 536889472 608716928
(branch 22 536873088 604506240 541067392 608700544
(hit 25 27)
(branch 26 541067392 541591680 608176256 608700544
(hit 25 25)
(exclude 111)))
(branch 19 536889472 608192640 537413760 608716928
(branch 22 536889472 603998336 541083776 608192640
(hit 25 36)
(branch 26 541083776 541083776 608192640 608192640
(hit 25 30)
(exclude 111)))
(branch 22 537413760 604522624 541608064 608716928
(branch 26 537413760 537413760 604522624 604522624
(hit 25 24)
(exclude 120))
(exclude 139))))))
(hit 22 42))
(branch 18 536871936 541590656 537134080 537134208
(hit 22 36)
(hit 18 40)))
(branch 10 536870976 604768320 536872000 537658432
(branch 18 536870976 604506176 537133120 537135168
(hit 22 30)
(hit 18 34))
(branch 18 536872000 537396288 537134144 537134144
(hit 18 32)
(hit 14 24))))
(branch 6 536870920 608453640 536870984 604243016
(branch 10 536870920 608452616 536871944 541328392
(branch 18 536870920 608190472 537133064 537149448
(hit 22 24)
(hit 18 28))
(branch 18 536871944 541066248 537134088 537134088
(hit 18 26)
(hit 14 24)))
(branch 26 536870984 537134152 603979848 603979848
(hit 14 24)
(hit 18 24))))
(branch 3 1610612736 1611139200 1610612744 1610612744
(hit 26 0)
(hit 23 0))))
(branch 29 134217728 1483763936 671088640 1749041344
(branch 30 134217728 410022112 1207959552 1210065056
(branch 5 134217728 410022080 134217760 407916640
(branch 6 134217728 410022016 134217792 405811264
(branch 12 134217728 410017920 134221824 141561984
(branch 20 134217728 408969344 135266304 135291008
(branch 7 134217728 408969216 134217856 408969344
(branch 13 134217728 408961024 134225920 408969216
(hit 25 69)
(branch 14 134225920 408952832 134242304 408969216
(hit 25 67)
(branch 21 134242304 406872064 136339456 408969216
(hit 25 63)
(branch 22 136339456 404774912 140533760 408969216
(hit 25 61)
(exclude 145)))))
(branch 13 134217856 408961152 134226048 408969344
(branch 14 134217856 408944768 134234240 408961152
(hit 25 66)
(branch 21 134234240 406864000 136331392 408961152
(hit 25 57)
(branch 28 136331392 140525696 404766848 408961152
(hit 25 55)
(exclude 121))))
(branch 14 134226048 408952960 134242432 408969344
(branch 22 134226048 404758656 138420352 408952960
(hit 25 51)
(branch 28 138420352 140517504 406855808 408952960
(hit 25 49)
(exclude 117)))
(branch 21 134242432 406872192 136339584 408969344
(branch 22 134242432 402677888 138436736 406872192
(hit 25 60)
(branch 28 138436736 138436736 406872192 406872192
(hit 25 54)
(exclude 117)))
(branch 22 136339584 404775040 140533888 408969344
(branch 28 136339584 136339584 404775040 404775040
(hit 25 48)
(exclude 121))
(exclude 145))))))
(hit 22 66))
(branch 20 134221824 140513408 135270400 135270528
(hit 22 60)
(hit 18 64)))
(branch 12 134217792 405807168 134221888 137367616
(branch 20 134217792 404758592 135266368 135274560
(hit 22 54)
(hit 18 58))
(branch 20 134221888 136319040 135270464 135270464
(hit 18 56)
(hit 14 48))))
(branch 6 134217760 407916576 134217824 403705952
(branch 12 134217760 407912480 134221856 139464736
(branch 20 134217760 406863904 135266336 135282720
(hit 22 48)
(hit 18 52))
(branch 20 134221856 138416160 135270432 135270432
(hit 18 50)
(hit 14 48)))
(branch 28 134217824 135270496 402653280 402653280
(hit 14 48)
(hit 18 48))))
(branch 5 1207959552 1210065024 1207959584 1207959584
(hit 26 6)
(hit 23 6)))
(branch 6 671088640 1749041280 671088704 671088704
(branch 30 671088640 675299456 1744830464 1744830592
(hit 26 30)
(hit 28 0))
(hit 23 30))))
(branch 24 8388608 2122350080 25165824 25198080
(branch 9 8388608 2122349568 8389120 1417696768
(branch 10 8388608 2122348544 8389632 847262720
(branch 12 8388608 2122344448 8392704 243275776
(branch 27 8388608 1988126720 142606336 2021679104
(branch 29 8388608 1451255808 545259520 1686128640
(branch 30 8388608 377513984 1082130432 1115695104
(branch 11 8388608 377511936 8390656 377513984
(branch 13 8388608 377503744 8396800 377511936
(hit 25 93)
(branch 14 8396800 377495552 8413184 377511936
(hit 25 91)
(branch 25 8413184 343957504 41967616 377511936
(hit 25 87)
(branch 26 41967616 310403072 109076480 377511936
(hit 25 85)
(exclude 146)))))
(branch 13 8390656 377505792 8398848 377513984
(branch 14 8390656 377489408 8407040 377505792
(hit 25 90)
(branch 25 8407040 343951360 41961472 377505792
(hit 25 81)
(branch 28 41961472 109070336 310396928 377505792
(hit 25 79)
(exclude 141))))
(branch 14 8398848 377497600 8415232 377513984
(branch 26 8398848 310388736 75507712 377497600
(hit 25 75)
(branch 28 75507712 109062144 343943168 377497600
(hit 25 73)
(exclude 136)))
(branch 25 8415232 343959552 41969664 377513984
(branch 26 8415232 276850688 75524096 343959552
(hit 25 84)
(branch 28 75524096 75524096 343959552 343959552
(hit 25 78)
(exclude 136)))
(branch 26 41969664 310405120 109078528 377513984
(branch 28 41969664 41969664 310405120 310405120
(hit 25 72)
(exclude 141))
(exclude 146))))))
(hit 26 12))
(branch 30 545259520 612386816 1619001344 1619003392
(hit 26 36)
(hit 28 2)))
(branch 28 142606336 1753243648 411041792 411066368
(branch 13 142606336 1753235456 142614528 1216372736
(branch 14 142606336 1753219072 142622720 679493632
(hit 29 0)
(hit 28 32))
(branch 14 142614528 1216356352 142630912 142630912
(hit 28 8)
(hit 26 60)))
(hit 26 60)))
(branch 27 8392704 109058048 142610432 142610432
(hit 22 84)
(hit 23 60)))
(branch 29 8389632 310391808 545260544 545260544
(branch 12 8389632 310387712 8393728 41948160
(hit 22 78)
(hit 18 80))
(hit 23 36)))
(branch 30 8389120 343954944 1082130944 1082130944
(branch 10 8389120 343953920 8390144 276829696
(branch 12 8389120 343949824 8393216 75502080
(hit 22 72)
(hit 18 74))
(branch 12 8390144 276825600 8394240 8394240
(hit 18 72)
(hit 14 72)))
(hit 23 12)))
(branch 9 25165824 25197568 25166336 25187840
(branch 10 25165824 25196544 25166848 25179136
(branch 12 25165824 25192448 25169920 25171968
(hit 22 90)
(hit 18 88))
(branch 12 25166848 25175040 25170944 25170944
(hit 18 82)
(hit 14 72)))
(branch 14 25166336 25171456 25182720 25182720
(hit 14 72)
(hit 18 76)))))
(branch 17 32768 2147254272 163840 1431732224
(branch 18 32768 2146992128 294912 859078656
(branch 20 32768 2145943552 1081344 253263872
(branch 24 32768 2129166336 16809984 32014336
(branch 23 32768 2120777728 8421376 2122350592
(branch 27 32768 1986560000 134250496 2019590144
(branch 29 32768 1449689088 536903680 1682472960
(branch 30 32768 375947264 1073774592 1109950464
(branch 19 32768 375422976 557056 375947264
(branch 21 32768 373325824 2129920 375422976
(hit 25 117)
(branch 22 2129920 371228672 6324224 375422976
(hit 25 115)
(branch 25 6324224 341868544 39878656 375422976
(hit 25 111)
(branch 26 39878656 308314112 106987520 375422976
(hit 25 109)
(exclude 149)))))
(branch 21 557056 373850112 2654208 375947264
(branch 22 557056 369655808 4751360 373850112
(hit 25 114)
(branch 25 4751360 340295680 38305792 373850112
(hit 25 105)
(branch 28 38305792 105414656 306741248 373850112
(hit 25 103)
(exclude 148))))
(branch 22 2654208 371752960 6848512 375947264
(branch 26 2654208 304644096 69763072 371752960
(hit 25 99)
(branch 28 69763072 103317504 338198528 371752960
(hit 25 97)
(exclude 147)))
(branch 25 6848512 342392832 40402944 375947264
(branch 26 6848512 275283968 73957376 342392832
(hit 25 108)
(branch 28 73957376 73957376 342392832 342392832
(hit 25 102)
(exclude 147)))
(branch 26 40402944 308838400 107511808 375947264
(branch 28 40402944 40402944 308838400 308838400
(hit 25 96)
(exclude 148))
(exclude 149))))))
(hit 26 18))
(branch 30 536903680 608731136 1610645504 1611169792
(hit 26 42)
(hit 28 4)))
(branch 28 134250496 1751154688 402685952 408977408
(branch 21 134250496 1749057536 136347648 1214283776
(branch 22 134250496 1744863232 138444800 675315712
(hit 29 0)
(hit 28 34))
(branch 22 136347648 1210089472 140541952 140541952
(hit 28 10)
(hit 26 66)))
(hit 26 66)))
(branch 25 8421376 2088796160 41975808 1451261952
(branch 26 8421376 2021687296 75530240 880836608
(branch 28 8421376 1753251840 276856832 411074560
(hit 29 0)
(hit 28 64))
(branch 28 75530240 612401152 343965696 343965696
(hit 28 40)
(hit 26 90)))
(branch 30 41975808 377520128 1115717632 1115717632
(hit 26 90)
(hit 28 16))))
(branch 23 16809984 23625728 25198592 25198592
(hit 22 114)
(hit 23 90)))
(branch 27 1081344 119046144 135299072 135299072
(branch 24 1081344 102268928 17858560 18382848
(hit 22 108)
(hit 18 112))
(hit 23 66)))
(branch 29 294912 322207744 537165824 537165824
(branch 20 294912 321159168 1343488 51675136
(branch 24 294912 304381952 17072128 19169280
(hit 22 102)
(hit 18 106))
(branch 24 1343488 34897920 18120704 18120704
(hit 18 104)
(hit 14 96)))
(hit 23 42)))
(branch 30 163840 357990400 1073905664 1073905664
(branch 18 163840 357728256 425984 286687232
(branch 20 163840 356679680 1212416 85098496
(branch 24 163840 339902464 16941056 21135360
(hit 22 96)
(hit 18 100))
(branch 24 1212416 68321280 17989632 17989632
(hit 18 98)
(hit 14 96)))
(branch 28 425984 18251776 268861440 268861440
(hit 14 96)
(hit 18 96)))
(hit 23 18))))
(branch 15 65536 98024 98304 98304
(branch 7 65536 97896 65664 97920
(branch 11 65536 95848 67584 96352
(branch 13 65536 87656 73728 91208
(branch 14 65536 71272 81920 82472
(branch 3 65536 71264 65544 71272
(branch 5 65536 71232 65568 71264
(hit 5 117)
(branch 6 65568 71200 65632 71264
(hit 5 115)
(branch 9 65632 70752 66144 71264
(hit 5 111)
(branch 10 66144 70240 67168 71264
(hit 5 109)
(exclude 39)))))
(branch 5 65544 71240 65576 71272
(branch 6 65544 71176 65608 71240
(hit 5 114)
(branch 9 65608 70728 66120 71240
(hit 5 105)
(branch 12 66120 67144 70216 71240
(hit 5 103)
(exclude 13))))
(branch 6 65576 71208 65640 71272
(branch 10 65576 70184 66600 71208
(hit 5 99)
(branch 12 66600 67112 70696 71208
(hit 5 97)
(exclude 5)))
(branch 9 65640 70760 66152 71272
(branch 10 65640 69736 66664 70760
(hit 5 108)
(branch 12 66664 66664 70760 70760
(hit 5 102)
(exclude 5)))
(branch 10 66152 70248 67176 71272
(branch 12 66152 66152 70248 70248
(hit 5 96)
(exclude 13))
(exclude 39))))))
(hit 6 96))
(branch 14 73728 74824 90112 90120
(hit 6 102)
(hit 7 96)))
(branch 12 67584 92256 71680 71776
(branch 5 67584 92224 67616 84064
(branch 6 67584 92160 67648 75840
(hit 8 96)
(hit 7 104))
(branch 6 67616 84000 67680 67680
(hit 7 98)
(hit 6 108)))
(hit 6 108)))
(branch 9 65664 97408 66176 87680
(branch 10 65664 96384 66688 78976
(branch 12 65664 92288 69760 71808
(hit 8 96)
(hit 7 112))
(branch 12 66688 74880 70784 70784
(hit 7 106)
(hit 6 114)))
(branch 14 66176 71296 82560 82560
(hit 6 114)
(hit 7 100))))
(hit 9 96)))
(branch 23 256 8323560 8388864 8388864
(branch 16 256 8258024 65792 66024
(branch 7 256 8257896 384 8257920
(branch 19 256 7733608 524544 7864672
(branch 21 256 5636456 2097408 6553928
(branch 22 256 1442152 4194560 4325672
(branch 3 256 1442144 264 1442152
(branch 5 256 1442112 288 1442144
(hit 5 93)
(branch 6 288 1442080 352 1442144
(hit 5 91)
(branch 17 352 1311072 131424 1442144
(hit 5 87)
(branch 18 131424 1180000 393568 1442144
(hit 5 85)
(exclude 46)))))
(branch 5 264 1442120 296 1442152
(branch 6 264 1442056 328 1442120
(hit 5 90)
(branch 17 328 1311048 131400 1442120
(hit 5 81)
(branch 20 131400 393544 1179976 1442120
(hit 5 79)
(exclude 19))))
(branch 6 296 1442088 360 1442152
(branch 18 296 1179944 262440 1442088
(hit 5 75)
(branch 20 262440 393512 1311016 1442088
(hit 5 73)
(exclude 10)))
(branch 17 360 1311080 131432 1442152
(branch 18 360 1048936 262504 1311080
(hit 5 84)
(branch 20 262504 262504 1311080 1311080
(hit 5 78)
(exclude 10)))
(branch 18 131432 1180008 393576 1442152
(branch 20 131432 131432 1180008 1180008
(hit 5 72)
(exclude 19))
(exclude 46))))))
(hit 6 72))
(branch 22 2097408 2359624 6291712 6291720
(hit 6 78)
(hit 7 72)))
(branch 20 524544 6816096 1573120 1573216
(branch 5 524544 6816064 524576 4718944
(branch 6 524544 6816000 524608 2621760
(hit 8 72)
(hit 7 80))
(branch 6 524576 4718880 524640 524640
(hit 7 74)
(hit 6 84)))
(hit 6 84)))
(branch 17 384 8126848 131456 5636480
(branch 18 384 7864704 262528 3408256
(branch 20 384 6816128 1048960 1573248
(hit 8 72)
(hit 7 88))
(branch 20 262528 2359680 1311104 1311104
(hit 7 82)
(hit 6 90)))
(branch 22 131456 1442176 4325760 4325760
(hit 6 90)
(hit 7 76))))
(branch 7 65792 65896 65920 65920
(hit 3 90)
(hit 4 90)))
(hit 9 72)))
(branch 27 16 118427416 134217744 134217744
(branch 8 16 118427160 272 983320
(branch 16 16 118361624 65552 69144
(branch 11 16 118359576 2064 118360080
(branch 19 16 117835288 524304 117966352
(branch 25 16 84280856 33554448 100926488
(branch 26 16 17171992 67108880 67240472
(branch 3 16 17171984 24 17171992
(branch 9 16 17171472 528 17171984
(hit 5 69)
(branch 10 528 17170960 1552 17171984
(hit 5 67)
(branch 17 1552 17040912 132624 17171984
(hit 5 63)
(branch 18 132624 16909840 394768 17171984
(hit 5 61)
(exclude 123)))))
(branch 9 24 17171480 536 17171992
(branch 10 24 17170456 1048 17171480
(hit 5 66)
(branch 17 1048 17040408 132120 17171480
(hit 5 57)
(branch 24 132120 394264 16909336 17171480
(hit 5 55)
(exclude 30))))
(branch 10 536 17170968 1560 17171992
(branch 18 536 16908824 262680 17170968
(hit 5 51)
(branch 24 262680 393752 17039896 17170968
(hit 5 49)
(exclude 25)))
(branch 17 1560 17040920 132632 17171992
(branch 18 1560 16778776 263704 17040920
(hit 5 60)
(branch 24 263704 263704 17040920 17040920
(hit 5 54)
(exclude 25)))
(branch 18 132632 16909848 394776 17171992
(branch 24 132632 132632 16909848 16909848
(hit 5 48)
(exclude 30))
(exclude 123))))))
(hit 6 48))
(branch 26 33554448 33817624 100663312 100663320
(hit 6 54)
(hit 7 48)))
(branch 24 524304 101189136 17301520 17303056
(branch 9 524304 101188624 524816 67634704
(branch 10 524304 101187600 525328 34079760
(hit 8 48)
(hit 7 56))
(branch 10 524816 67633680 525840 525840
(hit 7 50)
(hit 6 60)))
(hit 6 60)))
(branch 17 2064 118229008 133136 84281360
(branch 18 2064 117966864 264208 50595856
(branch 24 2064 101189648 16779280 17303568
(hit 8 48)
(hit 7 64))
(branch 24 264208 33818640 17041424 17041424
(hit 7 58)
(hit 6 66)))
(branch 26 133136 17172496 67242000 67242000
(hit 6 66)
(hit 7 52))))
(branch 11 65552 67096 67600 67600
(hit 3 66)
(hit 4 66)))
(branch 19 272 459032 524560 524560
(branch 16 272 393496 65808 65816
(hit 3 60)
(hit 2 64))
(hit 4 60)))
(hit 9 48)))
(branch 29 4 322122548 536870916 536870916
(branch 4 4 322122532 20 50529044
(branch 8 4 322122276 260 3342628
(branch 16 4 322056740 65540 78372
(branch 13 4 322048548 8196 322052100
(branch 21 4 319951396 2097156 320868868
(branch 25 4 286396964 33554436 303042596
(branch 28 4 17961508 268435460 268567076
(branch 5 4 17961476 36 17961508
(branch 9 4 17960964 516 17961476
(hit 5 45)
(branch 12 516 17957380 4612 17961476
(hit 5 43)
(branch 17 4612 17830404 135684 17961476
(hit 5 39)
(branch 20 135684 16912900 1184260 17961476
(hit 5 37)
(exclude 125)))))
(branch 9 36 17960996 548 17961508
(branch 12 36 17956900 4132 17960996
(hit 5 42)
(branch 17 4132 17829924 135204 17960996
(hit 5 33)
(branch 24 135204 1183780 16912420 17960996
(hit 5 31)
(exclude 63))))
(branch 12 548 17957412 4644 17961508
(branch 20 548 16908836 1049124 17957412
(hit 5 27)
(branch 24 1049124 1180196 17826340 17957412
(hit 5 25)
(exclude 52)))
(branch 17 4644 17830436 135716 17961508
(branch 20 4644 16781860 1053220 17830436
(hit 5 36)
(branch 24 1053220 1053220 17830436 17830436
(hit 5 30)
(exclude 52)))
(branch 20 135716 16912932 1184292 17961508
(branch 24 135716 135716 16912932 16912932
(hit 5 24)
(exclude 63))
(exclude 125))))))
(hit 6 24))
(branch 28 33554436 34607140 301989892 301989924
(hit 6 30)
(hit 7 24)))
(branch 24 2097156 304091652 18874372 18878980
(branch 9 2097156 304091140 2097668 270537220
(branch 12 2097156 304087044 2101252 35655684
(hit 8 24)
(hit 7 32))
(branch 12 2097668 270533124 2101764 2101764
(hit 7 26)
(hit 6 36)))
(hit 6 36)))
(branch 17 8196 321921028 139268 286400516
(branch 20 8196 320872452 1056772 51388420
(branch 24 8196 304095236 16785412 18882564
(hit 8 24)
(hit 7 40))
(branch 24 1056772 34611204 17833988 17833988
(hit 7 34)
(hit 6 42)))
(branch 28 139268 17965060 268574724 268574724
(hit 6 42)
(hit 7 28))))
(branch 13 65540 70180 73732 73732
(hit 3 42)
(hit 4 42)))
(branch 21 260 1245476 2097412 2097412
(branch 16 260 1179940 65796 65828
(hit 3 36)
(hit 2 40))
(hit 4 36)))
(branch 25 20 16974612 33554452 33554452
(branch 8 20 16974356 276 196884
(branch 16 20 16908820 65556 66068
(hit 3 30)
(hit 2 34))
(branch 16 276 131348 65812 65812
(hit 2 32)
(hit 1 0)))
(hit 4 30)))
(hit 9 24)))
(branch 30 2 357913942 1073741826 1073741826
(branch 2 2 357913938 6 286331158
(branch 4 2 357913922 18 84215058
(branch 8 2 357913666 258 5570882
(branch 16 2 357848130 65538 87106
(branch 14 2 357831746 16386 357842946
(branch 22 2 353637442 4194306 356520962
(branch 26 2 286528578 67108866 336597058
(branch 28 2 18093122 268435458 268698690
(branch 6 2 18093058 66 18093122
(branch 10 2 18092034 1026 18093058
(hit 5 21)
(branch 12 1026 18088962 5122 18093058
(hit 5 19)
(branch 18 5122 17830914 267266 18093058
(hit 5 15)
(branch 20 267266 17044482 1315842 18093058
(hit 5 13)
(exclude 128)))))
(branch 10 66 18092098 1090 18093122
(branch 12 66 18088002 4162 18092098
(hit 5 18)
(branch 18 4162 17829954 266306 18092098
(hit 5 9)
(branch 24 266306 1314882 17043522 18092098
(hit 5 7)
(exclude 81))))
(branch 12 1090 18089026 5186 18093122
(branch 20 1090 17040450 1049666 18089026
(hit 5 3)
(branch 24 1049666 1311810 17826882 18089026
(hit 5 1)
(exclude 72)))
(branch 18 5186 17830978 267330 18093122
(branch 20 5186 16782402 1053762 17830978
(hit 5 12)
(branch 24 1053762 1053762 17830978 17830978
(hit 5 6)
(exclude 72)))
(branch 20 267330 17044546 1315906 18093122
(branch 24 267330 267330 17044546 17044546
(hit 5 0)
(exclude 81))
(exclude 128))))))
(hit 6 0))
(branch 28 67108866 68161602 335544322 335544386
(hit 6 6)
(hit 7 0)))
(branch 24 4194306 339743746 20971522 20976642
(branch 10 4194306 339742722 4195330 272634882
(branch 12 4194306 339738626 4198402 71307266
(hit 8 0)
(hit 7 8))
(branch 12 4195330 272630786 4199426 4199426
(hit 7 2)
(hit 6 12)))
(hit 6 12)))
(branch 18 16386 357580802 278530 286539778
(branch 20 16386 356532226 1064962 84951042
(branch 24 16386 339755010 16793602 20987906
(hit 8 0)
(hit 7 16))
(branch 24 1064962 68173826 17842178 17842178
(hit 7 10)
(hit 6 18)))
(branch 28 278530 18104322 268713986 268713986
(hit 6 18)
(hit 7 4))))
(branch 14 65538 70722 81922 81922
(hit 3 18)
(hit 4 18)))
(branch 22 258 1376578 4194562 4194562
(branch 16 258 1311042 65794 65858
(hit 3 12)
(hit 2 16))
(hit 4 12)))
(branch 26 18 17106194 67108882 67108882
(branch 8 18 17105938 274 327954
(branch 16 18 17040402 65554 66578
(hit 3 6)
(hit 2 10))
(branch 16 274 262418 65810 65810
(hit 2 8)
(hit 1 0)))
(hit 4 6)))
(branch 28 6 17895702 268435462 268435462
(branch 4 6 17895686 22 16843030
(branch 8 6 17895430 262 1114374
(branch 16 6 17829894 65542 69638
(hit 3 0)
(hit 2 4))
(branch 16 262 1048838 65798 65798
(hit 2 2)
(hit 1 0)))
(branch 24 22 65814 16777238 16777238
(hit 1 0)
(hit 2 0)))
(hit 4 0)))
(hit 9 0)))
(hit 30 0))
(hit 0 0))
theorem checked : ok tree 0 4294967295 = true := by decide +kernel
theorem complete (s : Nat) (hs : s &&& 4294967295 = s)
    (a : antiTest s) (c : independentTest s) : represented s :=
  sound s hs a c tree 0 4294967295 (by simp) hs checked
#print axioms comparable
#print axioms relabel
#print axioms checked
#print axioms complete
end Supports
