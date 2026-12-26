import UltimateL_WoodinGHSlidingPatch
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}

set_predicate GhSlideChoice / ghSlideChoice_m (w R z E B n h) in M using Z.1 :=
  ⟪WadgeMap(w,R,h) ∧ ∀ c ∈ R, ∀ y ∈ R, rd_entry0_sat_l(c,y,h) →
    rd_entry0_sat_l(z,n,c) → (c ∈ E ↔ y ∈ B)⟫

include Z in
set_option maxHeartbeats 1030000 in
/-- A countable sequence of local reductions, selected in the model,
can be joined on the clopen partition given by the z-th digit. -/
theorem gh_sliding_join (real : Baire_d J w R) (dc : Dc_d J w)
    (zw : M.mem z w)
    (localRed : ∀ n, M.mem n w → ∃ h, GhSlideChoice w R z E B n h) :
    Reduces (M:=M) w R E B := by
  obtain ⟨V,vs⟩ := ZF.exists_functionSpace Z J R R
  obtainₛ L,un := ⟪w ∪ V⟫
  obtainₛ P,_rel,read := ⟪n,h ∈ L | GhSlideChoice(w,R,z,E,B,n,h)⟫ using J
  have total n (nw : M.mem n w) : ∃ h, M.mem h V ∧ Rd_entry_d n h P := by
    obtain ⟨h,good⟩ := localRed n nw
    have hv := (vs h).mpr (fn0_function_l K good.1.1)
    exact ⟨h,hv,(read n h).mpr ⟨(un n).mpr (.inl nw),(un h).mpr (.inr hv),good⟩⟩
  obtain ⟨F,ff,pass⟩ := dc_uniformize_l Z real.1 dc total
  have good n h (nh : Rd_entry_d n h F) : GhSlideChoice w R z E B n h :=
    ((read n h).mp (pass n h nh)).2.2
  obtainₛ (point) G,gf,row := ⟪c ∈ R ↦ y ∈ R |
    ∃ n ∈ w, ∃ h ∈ V, rd_entry0_sat_l(z,n,c) ∧ rd_entry0_sat_l(n,h,F) ∧ rd_entry0_sat_l(c,y,h)⟫ using J
  case value =>
    intro c cr
    obtain ⟨n,nw,zn⟩ := ((real.2 c).mp cr).2.2 z zw
    obtain ⟨h,hv,nh⟩ := ff.2.1 n nw
    have hf := (vs h).mp hv
    obtain ⟨y,yr,cy⟩ := hf.2.2 c cr
    refine ⟨y,yr,⟨n,nw,h,hv,zn,nh,cy⟩,?_⟩
    rintro t ⟨m,_,k,_,zm,mk,ct⟩
    obtain rfl := ((real.2 c).mp cr).1.2 z _ _ zn zm
    obtain rfl := (fn0_function_l K ff).1.2 n _ _ nh mk
    exact hf.1.2 c _ _ cy ct
  refine ⟨G,⟨fn0_of_function_l K gf,?_⟩,?_⟩
  · intro c cr y yr cy i iw
    obtain ⟨_,n,_,h,_,zn,nh,hy⟩ := (row c y).mp cy
    obtain ⟨p,pw,near⟩ := (good n h nh).1.2 c cr y yr hy i iw
    obtain ⟨e,se,ew⟩ := real.1.1.2 z zw
    obtain ⟨d,dw,pd,ed⟩ := gh_max_nat Z (real.1.isOrdinal K) pw ew
    refine ⟨d,dw,?_⟩
    intro u ur v vr uv close
    obtain ⟨_,m,_,k,_,zm,mk,kv⟩ := (row u v).mp uv
    have un' := close z (ed z se.predecessor_mem) n zn
    obtain rfl := ((real.2 u).mp ur).1.2 z _ _ un' zm
    obtain rfl := (fn0_function_l K ff).1.2 n _ _ nh mk
    exact near u ur v vr kv (fun j jp => close j (pd j jp))
  · intro c cr y yr cy
    obtain ⟨_,n,_,h,_,zn,nh,hy⟩ := (row c y).mp cy
    exact (good n h nh).2 c cr y yr hy zn

#print axioms gh_sliding_join
end UltimateL.Intro.RankMarker
