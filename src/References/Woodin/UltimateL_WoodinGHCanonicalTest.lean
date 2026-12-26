import UltimateL_WoodinGHFixedComparison

/-! Canonical indices and a parameter-free choice of test. Under the trace
hypothesis every captured real satisfies the test, in the ambient model
itself. The proof does not need an elementary comparison with a rank cut. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Maximality
open UltimateL.Intro.Remark44.Bounded
open UltimateL.Intro.WeakCollapse
variable {V : Structure.{0}} (C : V.Models ZFC)
local_alias "D" => ZFC.models_zf_l C

theorem gh_index_unique {M : Structure.{0}} (Z : M.Models ZF)
    {w a b f g : M.Domain} (idx : Kc_index_d (kp_pair_l (ZF.modelsKP Z)) w a b)
    (other : Kc_index_d (kp_pair_l (ZF.modelsKP Z)) w f g) :
    a = f ∧ b = g := by
  have both (n) (hn : M.mem n w) :
      ∃ i j, (Rd_entry_d n i a ∧ Rd_entry_d n j b) ∧
        (Rd_entry_d n i f ∧ Rd_entry_d n j g) := by
    obtain ⟨i,_,hi⟩ := idx.fst.2.1 n hn
    obtain ⟨j,_,hj⟩ := idx.snd.2.1 n hn
    exact ⟨i,j,⟨hi,hj⟩,(other.read n i j).mpr ((idx.read n i j).mp ⟨hi,hj⟩)⟩
  constructor
  · apply idx.fst.ext_l Z.1 other.fst
    intro n hn
    obtain ⟨i,_,⟨h,_⟩,k,_⟩ := both n hn
    exact ⟨i,h,k⟩
  · apply idx.snd.ext_l Z.1 other.snd
    intro n hn
    obtain ⟨_,j,⟨_,h⟩,_,k⟩ := both n hn
    exact ⟨j,h,k⟩

def GhFixedPass (w R x : V.Domain) : Prop :=
  ∃ f g, Kc_index_d (pairs C) w f g ∧ GhFixedWitness (M := V) w R x f g

theorem gh_fixed_pass_iff {w R x f g : V.Domain} (idx : Kc_index_d (pairs C) w f g) :
    GhFixedPass C w R x ↔ GhFixedWitness (M := V) w R x f g := by
  constructor
  · rintro ⟨a,b,ab,hit⟩
    obtain ⟨rfl,rfl⟩ := gh_index_unique D ab idx
    exact hit
  · exact fun hit => ⟨f,g,idx,hit⟩

set_option maxHeartbeats 1800000 in
theorem gh_fixed_of_capture {w R Γ x : V.Domain} (hr : Baire_d (pairs C) w R)
    (good : TopGamma (M := V) w R Γ) (trace : Trace (M := V) R Γ)
    (xr : V.mem x R) (cap : RealCapture D R Γ x) : GhFixedPass C w R x := by
  obtain ⟨A,S,hA,s,z,rfl⟩ := cap
  let B := la_model_zf_l S D s.transitive
  let HZ := ZFC.models_zf_l (hod_zfc B)
  let L := relativeModel D S
  let K := hod_model_l B
  let inner := relativeHOD_inner D s.transitive
  obtain ⟨v,hv⟩ := ZF.exists_omega HZ
  obtain ⟨f,g,idx⟩ := kc_index_exists_l HZ hv
  have eq : w = v.val.val := hr.1.eq_l D.1
    (image_omega_kp_l _ inner.inj inner.full HZ (ZF.modelsKP D) hv)
  obtain ⟨E,er,pass⟩ := gh_fixed_relative C hr ((good A).mp hA).1 s (x := z) hv idx xr
    (hod_od_l z.property)
  let j := la_inner_l D s.transitive
  let e : FullMap L V := ⟨Subtype.val,j.inj,j.full⟩
  have es : V.MemberSubset E.val R := (image_subset_iff_l _ j.inj j.full).mpr er
  have top : UniversalBaire (M := V) w R E.val := by
    obtain ⟨p,T,pair,tc,law⟩ := trace
    let t : Seed (M := V) Γ R T := ⟨p,fun y => (pair y).trans or_comm,tc⟩
    have at' := la_transitive_l T (ZF.models_kpi_l D) t.transitive (t.contains_left D) hA
    exact ((good E.val).mp ((law E.val).mpr ⟨es,Wadge.subsets D s t at' E.val E.property⟩)).2
  have up := idx.image_l HZ D _ inner.inj inner.full hv
  have ix : Kc_index_d (pairs C) w f.val.val g.val.val := eq.symm ▸ up
  refine ⟨f.val.val,g.val.val,ix,E.val,trivial,es,top,?_⟩
  let args : Fin 3 → L.Domain := fun i => [z.val,f.val,g.val].get i
  have moved := (rt_truth_of_full_real_set e (A := E) (R := s.real D)
    (ghTraceReal decode decode_closed) args).mp pass
  have same : e.map ∘ args = fun i => [z.val.val,f.val.val,g.val.val].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  exact (congrArg (Rt_truth_d (M := V) E.val R (ghTraceReal decode decode_closed)) same).mp moved

#print axioms gh_index_unique
#print axioms gh_fixed_pass_iff
#print axioms gh_fixed_of_capture
end UltimateL.Intro.RankMarker
