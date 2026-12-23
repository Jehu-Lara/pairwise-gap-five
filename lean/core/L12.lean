import Lower
open Lower Lean Grind
set_option maxRecDepth 20000
namespace L12
/-- block sizes [6, 5, 1], marginals ['713/2174', '1389/4348', '1533/4348'] -/
def C : Cert := { n := 12, Ts := [2113, 2177, 2305, 2561, 3073, 2114, 2178, 2306, 2562, 3074, 2116, 2180, 2308, 2564, 3076, 2120, 2184, 2312, 2568, 3080, 2128, 2192, 2320, 2576, 3088, 2144, 2208, 2336, 2592, 3104], p := [(63,1426),(1984,1389),(2048,1533)], U := 4348, K := 30, dd := 4, c0p := 12, c0n := 0 , qp := [(0,0,14),(1,1,14),(2,2,14),(3,3,14),(4,4,14),(5,5,14),(6,6,18),(7,7,18),(8,8,18),(9,9,18),(10,10,18),(11,11,108),(0,1,2),(0,2,2),(0,3,2),(0,4,2),(0,5,2),(1,2,2),(1,3,2),(1,4,2),(1,5,2),(2,3,2),(2,4,2),(2,5,2),(3,4,2),(3,5,2),(4,5,2),(6,7,2),(6,8,2),(6,9,2),(6,10,2),(7,8,2),(7,9,2),(7,10,2),(8,9,2),(8,10,2),(9,10,2)] , qn := [(0,6,2),(0,7,2),(0,8,2),(0,9,2),(0,10,2),(1,6,2),(1,7,2),(1,8,2),(1,9,2),(1,10,2),(2,6,2),(2,7,2),(2,8,2),(2,9,2),(2,10,2),(3,6,2),(3,7,2),(3,8,2),(3,9,2),(3,10,2),(4,6,2),(4,7,2),(4,8,2),(4,9,2),(4,10,2),(5,6,2),(5,7,2),(5,8,2),(5,9,2),(5,10,2),(0,11,14),(1,11,14),(2,11,14),(3,11,14),(4,11,14),(5,11,14),(6,11,16),(7,11,16),(8,11,16),(9,11,16),(10,11,16)], a := 34784, b := 25113 }
theorem hc : chk C = true := by decide +kernel
theorem h0 : rows C 0 128 = true := by decide +kernel
theorem h1 : rows C 128 128 = true := by decide +kernel
theorem h2 : rows C 256 128 = true := by decide +kernel
theorem h3 : rows C 384 128 = true := by decide +kernel
theorem h4 : rows C 512 128 = true := by decide +kernel
theorem h5 : rows C 640 128 = true := by decide +kernel
theorem h6 : rows C 768 128 = true := by decide +kernel
theorem h7 : rows C 896 128 = true := by decide +kernel
theorem h8 : rows C 1024 128 = true := by decide +kernel
theorem h9 : rows C 1152 128 = true := by decide +kernel
theorem h10 : rows C 1280 128 = true := by decide +kernel
theorem h11 : rows C 1408 128 = true := by decide +kernel
theorem h12 : rows C 1536 128 = true := by decide +kernel
theorem h13 : rows C 1664 128 = true := by decide +kernel
theorem h14 : rows C 1792 128 = true := by decide +kernel
theorem h15 : rows C 1920 128 = true := by decide +kernel
theorem h16 : rows C 2048 128 = true := by decide +kernel
theorem h17 : rows C 2176 128 = true := by decide +kernel
theorem h18 : rows C 2304 128 = true := by decide +kernel
theorem h19 : rows C 2432 128 = true := by decide +kernel
theorem h20 : rows C 2560 128 = true := by decide +kernel
theorem h21 : rows C 2688 128 = true := by decide +kernel
theorem h22 : rows C 2816 128 = true := by decide +kernel
theorem h23 : rows C 2944 128 = true := by decide +kernel
theorem h24 : rows C 3072 128 = true := by decide +kernel
theorem h25 : rows C 3200 128 = true := by decide +kernel
theorem h26 : rows C 3328 128 = true := by decide +kernel
theorem h27 : rows C 3456 128 = true := by decide +kernel
theorem h28 : rows C 3584 128 = true := by decide +kernel
theorem h29 : rows C 3712 128 = true := by decide +kernel
theorem h30 : rows C 3840 128 = true := by decide +kernel
theorem h31 : rows C 3968 128 = true := by decide +kernel
theorem all (s : Nat) (h : s < 2^C.n) : row C s = true := by
  have h : s < 4096 := h
  by_cases k0 : s < 128
  · exact rows_ok C 0 128 h0 s (by omega) (by omega)
  by_cases k1 : s < 256
  · exact rows_ok C 128 128 h1 s (by omega) (by omega)
  by_cases k2 : s < 384
  · exact rows_ok C 256 128 h2 s (by omega) (by omega)
  by_cases k3 : s < 512
  · exact rows_ok C 384 128 h3 s (by omega) (by omega)
  by_cases k4 : s < 640
  · exact rows_ok C 512 128 h4 s (by omega) (by omega)
  by_cases k5 : s < 768
  · exact rows_ok C 640 128 h5 s (by omega) (by omega)
  by_cases k6 : s < 896
  · exact rows_ok C 768 128 h6 s (by omega) (by omega)
  by_cases k7 : s < 1024
  · exact rows_ok C 896 128 h7 s (by omega) (by omega)
  by_cases k8 : s < 1152
  · exact rows_ok C 1024 128 h8 s (by omega) (by omega)
  by_cases k9 : s < 1280
  · exact rows_ok C 1152 128 h9 s (by omega) (by omega)
  by_cases k10 : s < 1408
  · exact rows_ok C 1280 128 h10 s (by omega) (by omega)
  by_cases k11 : s < 1536
  · exact rows_ok C 1408 128 h11 s (by omega) (by omega)
  by_cases k12 : s < 1664
  · exact rows_ok C 1536 128 h12 s (by omega) (by omega)
  by_cases k13 : s < 1792
  · exact rows_ok C 1664 128 h13 s (by omega) (by omega)
  by_cases k14 : s < 1920
  · exact rows_ok C 1792 128 h14 s (by omega) (by omega)
  by_cases k15 : s < 2048
  · exact rows_ok C 1920 128 h15 s (by omega) (by omega)
  by_cases k16 : s < 2176
  · exact rows_ok C 2048 128 h16 s (by omega) (by omega)
  by_cases k17 : s < 2304
  · exact rows_ok C 2176 128 h17 s (by omega) (by omega)
  by_cases k18 : s < 2432
  · exact rows_ok C 2304 128 h18 s (by omega) (by omega)
  by_cases k19 : s < 2560
  · exact rows_ok C 2432 128 h19 s (by omega) (by omega)
  by_cases k20 : s < 2688
  · exact rows_ok C 2560 128 h20 s (by omega) (by omega)
  by_cases k21 : s < 2816
  · exact rows_ok C 2688 128 h21 s (by omega) (by omega)
  by_cases k22 : s < 2944
  · exact rows_ok C 2816 128 h22 s (by omega) (by omega)
  by_cases k23 : s < 3072
  · exact rows_ok C 2944 128 h23 s (by omega) (by omega)
  by_cases k24 : s < 3200
  · exact rows_ok C 3072 128 h24 s (by omega) (by omega)
  by_cases k25 : s < 3328
  · exact rows_ok C 3200 128 h25 s (by omega) (by omega)
  by_cases k26 : s < 3456
  · exact rows_ok C 3328 128 h26 s (by omega) (by omega)
  by_cases k27 : s < 3584
  · exact rows_ok C 3456 128 h27 s (by omega) (by omega)
  by_cases k28 : s < 3712
  · exact rows_ok C 3584 128 h28 s (by omega) (by omega)
  by_cases k29 : s < 3840
  · exact rows_ok C 3712 128 h29 s (by omega) (by omega)
  by_cases k30 : s < 3968
  · exact rows_ok C 3840 128 h30 s (by omega) (by omega)
  by_cases k31 : s < 4096
  · exact rows_ok C 3968 128 h31 s (by omega) (by omega)
  omega
variable (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
/-- the gap for 12 elements is at least 34784/25113 -/
theorem cota : GapAtLeast R 12 34784 25113 := gap C hc all
#print axioms cota
end L12
