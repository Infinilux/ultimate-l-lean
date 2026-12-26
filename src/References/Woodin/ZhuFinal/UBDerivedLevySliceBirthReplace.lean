import UBDerivedLevySliceBirth
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M X:Structure.{0}} (Z:M.Models ZF)(ZX:X.Models ZF)
set_option maxHeartbeats 12000000
include Z ZX in
/-- A bounded initial-block change with fixed high generic preserves
literal bounded real births in a common realization. -/
theorem zhu_slice_birth_replace {w lam K D0 D1 B0 B1 D P0 R0 P1 R1 Q0 T0 Q1 T1 A U a:M.Domain}
    (j:FullMap M X)(hw:M.IsOmega w)(ol:M.IsOrdinal lam)(al:M.mem a lam)
    (s0:ZhuLevySlice Z w lam K D0 P0 R0)(s1:ZhuLevySlice Z w lam K D1 P1 R1)
    (l0:ZhuLevySlice Z w lam K B0 Q0 T0)(l1:ZhuLevySlice Z w lam K B1 Q1 T1)
    (hi:ZhuLevySlice Z w lam K D A U)
    (pt0:∀ξ,M.mem ξ D0↔M.mem ξ B0∨M.mem ξ D)
    (pt1:∀ξ,M.mem ξ D1↔M.mem ξ B1∨M.mem ξ D)
    (dj0:∀ξ,M.mem ξ B0→¬M.mem ξ D)(dj1:∀ξ,M.mem ξ B1→¬M.mem ξ D)
    (bound0:M.MemberSubset B0 a)(bound1:M.MemberSubset B1 a)
    {G0 G1:M.Domain→Prop}(g0:Generic_d M P0 R0 P0 G0)(g1:Generic_d M P1 R1 P1 G1)
    (same:∀p,M.mem p A→(G0 p↔G1 p))
    (ilow:Miso_over_d (extension_l M Z Q0 T0 Q0 (fun p=>M.mem p Q0∧G0 p))
      (extension_l M Z Q1 T1 Q1 (fun p=>M.mem p Q1∧G1 p))
      (Gval_d M Q0 T0 Q0 (fun p=>M.mem p Q0∧G0 p))
      (Gval_d M Q1 T1 Q1 (fun p=>M.mem p Q1∧G1 p)))
    (i:FullMap (extension_l M Z P0 R0 P0 G0) X)
    (ig:∀b y,Gval_d M P0 R0 P0 G0 b y→i.map y=j.map b)
    {x:X.Domain}:
    ZhuSliceBirth Z j w lam K D0 G0 x→ZhuSliceBirth Z j w lam K D1 G1 x:=by
  rintro ⟨xr,β,B,Q,T,βl,Bread,bs,bg,bi,big,y,yx⟩
  have ot:=ol.mem βl
  have oa:=ol.mem al
  have comp:=ol.compare_eq_l Z.1 βl al
  obtain ⟨γ,γl,bγ,aγ⟩:∃γ,M.mem γ lam∧M.MemberSubset β γ∧M.MemberSubset a γ:=by
    rcases comp with h|h|h
    · exact ⟨β,βl,fun _ h=>h,h.symm ▸ fun _ h=>h⟩
    · exact ⟨a,al,oa.transitive.memberSubset h,fun _ h=>h⟩
    · exact ⟨β,βl,fun _ h=>h,ot.transitive.memberSubset h⟩
  obtainₛ C0,c0 := ⟪ξ∈D0 | ξ∈γ⟫
  obtainₛ C1,c1 := ⟪ξ∈D1 | ξ∈γ⟫
  obtainₛ C,ch := ⟪ξ∈D | ξ∈γ⟫
  obtain ⟨P0',R0',ss0⟩:=zhu_levy_slice_exists Z (D:=C0) s0.positions
  obtain ⟨P1',R1',ss1⟩:=zhu_levy_slice_exists Z (D:=C1) s1.positions
  obtain ⟨A',U',hs⟩:=zhu_levy_slice_exists Z (D:=C) hi.positions
  have sub0:M.MemberSubset C0 D0:=fun ξ h=>((c0 ξ).mp h).1
  have sub1:M.MemberSubset C1 D1:=fun ξ h=>((c1 ξ).mp h).1
  have subh:M.MemberSubset C D:=fun ξ h=>((ch ξ).mp h).1
  have sb:M.MemberSubset B C0:=fun ξ h=>(c0 ξ).mpr ⟨((Bread ξ).mp h).1,bγ _ ((Bread ξ).mp h).2⟩
  obtain ⟨gg0,f0,fg0,v,vx⟩:=zhu_slice_birth_enlarge Z ZX j hw s0 bs ss0 sb sub0 g0 bg bi big i ig xr ⟨y,yx⟩
  obtain ⟨gg1,_,_,_⟩:=zhu_levy_slice_stage Z hw sub1 ss1 s1 g1
  let H0:=fun p=>M.mem p P0'∧G0 p
  let H1:=fun p=>M.mem p P1'∧G1 p
  have pl0 ξ :M.mem ξ C0↔M.mem ξ B0∨M.mem ξ C:=by
    rw [c0,pt0,ch];exact ⟨fun ⟨h,hγ⟩=>h.elim Or.inl (fun hd=>.inr ⟨hd,hγ⟩),
      fun h=>h.elim (fun hb=>⟨.inl hb,aγ _ (bound0 _ hb)⟩) (fun ⟨hd,hγ⟩=>⟨.inr hd,hγ⟩)⟩
  have pl1 ξ :M.mem ξ C1↔M.mem ξ B1∨M.mem ξ C:=by
    rw [c1,pt1,ch];exact ⟨fun ⟨h,hγ⟩=>h.elim Or.inl (fun hd=>.inr ⟨hd,hγ⟩),
      fun h=>h.elim (fun hb=>⟨.inl hb,aγ _ (bound1 _ hb)⟩) (fun ⟨hd,hγ⟩=>⟨.inr hd,hγ⟩)⟩
  have sl0:M.MemberSubset Q0 P0':=zhu_slice_sub_conditions Z l0 ss0 (fun ξ h=>(pl0 ξ).mpr (.inl h))
  have sl1:M.MemberSubset Q1 P1':=zhu_slice_sub_conditions Z l1 ss1 (fun ξ h=>(pl1 ξ).mpr (.inl h))
  have sh0:M.MemberSubset A' P0':=zhu_slice_sub_conditions Z hs ss0 (fun ξ h=>(pl0 ξ).mpr (.inr h))
  have sh1:M.MemberSubset A' P1':=zhu_slice_sub_conditions Z hs ss1 (fun ξ h=>(pl1 ξ).mpr (.inr h))
  have loweq0:(fun p=>M.mem p Q0∧H0 p)=(fun p=>M.mem p Q0∧G0 p):=funext fun p=>propext
    ⟨fun ⟨h,_,g⟩=>⟨h,g⟩,fun ⟨h,g⟩=>⟨h,sl0 p h,g⟩⟩
  have loweq1:(fun p=>M.mem p Q1∧H1 p)=(fun p=>M.mem p Q1∧G1 p):=funext fun p=>propext
    ⟨fun ⟨h,_,g⟩=>⟨h,g⟩,fun ⟨h,g⟩=>⟨h,sl1 p h,g⟩⟩
  have hsame p (hp:M.mem p A') : H0 p↔H1 p:=
    ⟨fun h=>⟨sh1 p hp,(same p (zhu_slice_sub_conditions Z hs hi subh p hp)).mp h.2⟩,
      fun h=>⟨sh0 p hp,(same p (zhu_slice_sub_conditions Z hs hi subh p hp)).mpr h.2⟩⟩
  have ilow':Miso_over_d (extension_l M Z Q0 T0 Q0 (fun p=>M.mem p Q0∧H0 p))
      (extension_l M Z Q1 T1 Q1 (fun p=>M.mem p Q1∧H1 p))
      (Gval_d M Q0 T0 Q0 (fun p=>M.mem p Q0∧H0 p))
      (Gval_d M Q1 T1 Q1 (fun p=>M.mem p Q1∧H1 p)):=by rw [loweq0,loweq1];exact ilow
  have iso:=zhu_levy_slice_matched_iso Z hw ss0 ss1 l0 l1 hs pl0 pl1
    (fun ξ h hd=>dj0 ξ h (subh _ hd)) (fun ξ h hd=>dj1 ξ h (subh _ hd)) gg0 gg1 hsame ilow'
  obtain ⟨f,onto,over⟩:=zhu_residual_iso_full iso.symm_l
  obtain ⟨v',vv⟩:=onto v
  exact ⟨xr,γ,C1,P1',R1',γl,c1,ss1,gg1,f.composed f0,
    fun b y hy=>fg0 _ _ ((over b y).mp hy),v',(congrArg f0.map vv).trans vx⟩
#print axioms zhu_slice_birth_replace
end UltimateL.RouteCol
