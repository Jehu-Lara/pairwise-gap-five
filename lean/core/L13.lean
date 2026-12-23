import Lower
open Lower Lean Grind
set_option maxRecDepth 20000
namespace L13
/-- block sizes [6, 6, 1], marginals ['109/362', '121/362', '66/181'] -/
def C : Cert := { n := 13, Ts := [4161, 4225, 4353, 4609, 5121, 6145, 4162, 4226, 4354, 4610, 5122, 6146, 4164, 4228, 4356, 4612, 5124, 6148, 4168, 4232, 4360, 4616, 5128, 6152, 4176, 4240, 4368, 4624, 5136, 6160, 4192, 4256, 4384, 4640, 5152, 6176], p := [(63,109),(4032,121),(4096,132)], U := 362, K := 36, dd := 4, c0p := 12, c0n := 0 , qp := [(0,0,18),(1,1,18),(2,2,18),(3,3,18),(4,4,18),(5,5,18),(6,6,18),(7,7,18),(8,8,18),(9,9,18),(10,10,18),(11,11,18),(12,12,132),(0,1,2),(0,2,2),(0,3,2),(0,4,2),(0,5,2),(1,2,2),(1,3,2),(1,4,2),(1,5,2),(2,3,2),(2,4,2),(2,5,2),(3,4,2),(3,5,2),(4,5,2),(6,7,2),(6,8,2),(6,9,2),(6,10,2),(6,11,2),(7,8,2),(7,9,2),(7,10,2),(7,11,2),(8,9,2),(8,10,2),(8,11,2),(9,10,2),(9,11,2),(10,11,2)] , qn := [(0,6,2),(0,7,2),(0,8,2),(0,9,2),(0,10,2),(0,11,2),(1,6,2),(1,7,2),(1,8,2),(1,9,2),(1,10,2),(1,11,2),(2,6,2),(2,7,2),(2,8,2),(2,9,2),(2,10,2),(2,11,2),(3,6,2),(3,7,2),(3,8,2),(3,9,2),(3,10,2),(3,11,2),(4,6,2),(4,7,2),(4,8,2),(4,9,2),(4,10,2),(4,11,2),(5,6,2),(5,7,2),(5,8,2),(5,9,2),(5,10,2),(5,11,2),(0,12,16),(1,12,16),(2,12,16),(3,12,16),(4,12,16),(5,12,16),(6,12,18),(7,12,18),(8,12,18),(9,12,18),(10,12,18),(11,12,18)], a := 2896, b := 2089 }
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
theorem h32 : rows C 4096 128 = true := by decide +kernel
theorem h33 : rows C 4224 128 = true := by decide +kernel
theorem h34 : rows C 4352 128 = true := by decide +kernel
theorem h35 : rows C 4480 128 = true := by decide +kernel
theorem h36 : rows C 4608 128 = true := by decide +kernel
theorem h37 : rows C 4736 128 = true := by decide +kernel
theorem h38 : rows C 4864 128 = true := by decide +kernel
theorem h39 : rows C 4992 128 = true := by decide +kernel
theorem h40 : rows C 5120 128 = true := by decide +kernel
theorem h41 : rows C 5248 128 = true := by decide +kernel
theorem h42 : rows C 5376 128 = true := by decide +kernel
theorem h43 : rows C 5504 128 = true := by decide +kernel
theorem h44 : rows C 5632 128 = true := by decide +kernel
theorem h45 : rows C 5760 128 = true := by decide +kernel
theorem h46 : rows C 5888 128 = true := by decide +kernel
theorem h47 : rows C 6016 128 = true := by decide +kernel
theorem h48 : rows C 6144 128 = true := by decide +kernel
theorem h49 : rows C 6272 128 = true := by decide +kernel
theorem h50 : rows C 6400 128 = true := by decide +kernel
theorem h51 : rows C 6528 128 = true := by decide +kernel
theorem h52 : rows C 6656 128 = true := by decide +kernel
theorem h53 : rows C 6784 128 = true := by decide +kernel
theorem h54 : rows C 6912 128 = true := by decide +kernel
theorem h55 : rows C 7040 128 = true := by decide +kernel
theorem h56 : rows C 7168 128 = true := by decide +kernel
theorem h57 : rows C 7296 128 = true := by decide +kernel
theorem h58 : rows C 7424 128 = true := by decide +kernel
theorem h59 : rows C 7552 128 = true := by decide +kernel
theorem h60 : rows C 7680 128 = true := by decide +kernel
theorem h61 : rows C 7808 128 = true := by decide +kernel
theorem h62 : rows C 7936 128 = true := by decide +kernel
theorem h63 : rows C 8064 128 = true := by decide +kernel
theorem all (s : Nat) (h : s < 2^C.n) : row C s = true := by
  have h : s < 8192 := h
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
  by_cases k32 : s < 4224
  · exact rows_ok C 4096 128 h32 s (by omega) (by omega)
  by_cases k33 : s < 4352
  · exact rows_ok C 4224 128 h33 s (by omega) (by omega)
  by_cases k34 : s < 4480
  · exact rows_ok C 4352 128 h34 s (by omega) (by omega)
  by_cases k35 : s < 4608
  · exact rows_ok C 4480 128 h35 s (by omega) (by omega)
  by_cases k36 : s < 4736
  · exact rows_ok C 4608 128 h36 s (by omega) (by omega)
  by_cases k37 : s < 4864
  · exact rows_ok C 4736 128 h37 s (by omega) (by omega)
  by_cases k38 : s < 4992
  · exact rows_ok C 4864 128 h38 s (by omega) (by omega)
  by_cases k39 : s < 5120
  · exact rows_ok C 4992 128 h39 s (by omega) (by omega)
  by_cases k40 : s < 5248
  · exact rows_ok C 5120 128 h40 s (by omega) (by omega)
  by_cases k41 : s < 5376
  · exact rows_ok C 5248 128 h41 s (by omega) (by omega)
  by_cases k42 : s < 5504
  · exact rows_ok C 5376 128 h42 s (by omega) (by omega)
  by_cases k43 : s < 5632
  · exact rows_ok C 5504 128 h43 s (by omega) (by omega)
  by_cases k44 : s < 5760
  · exact rows_ok C 5632 128 h44 s (by omega) (by omega)
  by_cases k45 : s < 5888
  · exact rows_ok C 5760 128 h45 s (by omega) (by omega)
  by_cases k46 : s < 6016
  · exact rows_ok C 5888 128 h46 s (by omega) (by omega)
  by_cases k47 : s < 6144
  · exact rows_ok C 6016 128 h47 s (by omega) (by omega)
  by_cases k48 : s < 6272
  · exact rows_ok C 6144 128 h48 s (by omega) (by omega)
  by_cases k49 : s < 6400
  · exact rows_ok C 6272 128 h49 s (by omega) (by omega)
  by_cases k50 : s < 6528
  · exact rows_ok C 6400 128 h50 s (by omega) (by omega)
  by_cases k51 : s < 6656
  · exact rows_ok C 6528 128 h51 s (by omega) (by omega)
  by_cases k52 : s < 6784
  · exact rows_ok C 6656 128 h52 s (by omega) (by omega)
  by_cases k53 : s < 6912
  · exact rows_ok C 6784 128 h53 s (by omega) (by omega)
  by_cases k54 : s < 7040
  · exact rows_ok C 6912 128 h54 s (by omega) (by omega)
  by_cases k55 : s < 7168
  · exact rows_ok C 7040 128 h55 s (by omega) (by omega)
  by_cases k56 : s < 7296
  · exact rows_ok C 7168 128 h56 s (by omega) (by omega)
  by_cases k57 : s < 7424
  · exact rows_ok C 7296 128 h57 s (by omega) (by omega)
  by_cases k58 : s < 7552
  · exact rows_ok C 7424 128 h58 s (by omega) (by omega)
  by_cases k59 : s < 7680
  · exact rows_ok C 7552 128 h59 s (by omega) (by omega)
  by_cases k60 : s < 7808
  · exact rows_ok C 7680 128 h60 s (by omega) (by omega)
  by_cases k61 : s < 7936
  · exact rows_ok C 7808 128 h61 s (by omega) (by omega)
  by_cases k62 : s < 8064
  · exact rows_ok C 7936 128 h62 s (by omega) (by omega)
  by_cases k63 : s < 8192
  · exact rows_ok C 8064 128 h63 s (by omega) (by omega)
  omega
variable (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
/-- the gap for 13 elements is at least 2896/2089 -/
theorem cota : GapAtLeast R 13 2896 2089 := gap C hc all
#print axioms cota
end L13
