import UltimateL_WoodinGHTinyHit

/-! The diagonal reads only positive original hits. Failure to return a value is allowed. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

open Pmax
variable {o d x y z u v h f g j i k l m n p s r E H R A U V D L G P : M.Domain}
variable {α β c q t Q Y' x' v' : M.Domain}

set_predicate GhTinyTest / ghTinyTest_m (w U o k) in M using Z, Z.1, K, J :=
  ⟪∃ q x, GhTinyName(w,k,q) ∧ GhCutDecodes(U,q,x) ∧ rd_entry0_sat_l(k,o,x)⟫

set_predicate GhTinyBit / ghTinyBit_m (w U o d k y) in M using Z, Z.1, K, J :=
  ⟪(GhTinyTest(w,U,o,k) ∧ GhEqual(y,d)) ∨ (¬ GhTinyTest(w,U,o,k) ∧ GhEqual(y,o))⟫

set_option maxHeartbeats 1900000 in
set_predicate GhTinyReal / ghTinyReal_m (w U x) in M using Z, Z.1, K, J :=
  ⟪∃ o d, Formula.satisfies_isEmpty_iff(o) ∧ Formula.satisfies_isSuccessor_iff(d,o) ∧
    Fn0_d(w,w,x) ∧ ∀ k y, rd_entry0_sat_l(k,y,x) → GhTinyBit(w,U,o,d,k,y)⟫

theorem gh_tiny_real_exists (hw : M.IsOmega w) (U : M.Domain) :
    ∃ x, GhTinyReal Z w U x := by
  obtain ⟨o,empty,ow⟩ := hw.1.1
  obtain ⟨d,suc,dw⟩ := hw.1.2 o ow
  obtainₛ (point) x,fn,law := ⟪k ∈ w ↦ y ∈ w | GhTinyBit(w,U,o,d,k,y)⟫ using J
  case value =>
    intro k _
    by_cases h : GhTinyTest Z w U o k
    · exact ⟨d,dw,.inl ⟨h,rfl⟩,fun _ a => (a.resolve_right fun e => e.1 h).2.symm⟩
    exact ⟨o,ow,.inr ⟨h,rfl⟩,fun _ a => (a.resolve_left fun e => h e.1).2.symm⟩
  exact ⟨x,o,d,empty,suc,fn0_of_function_l K fn,fun k y h => ((law k y).mp h).2⟩

theorem gh_tiny_real_unique (a : GhTinyReal Z w U x) (b : GhTinyReal Z w U y) : x = y := by
  obtain ⟨o,d,zero,suc,fx,read⟩ := a
  obtain ⟨e,v,empty,h,fy,law⟩ := b
  obtain rfl := Z.1.eq_of_same_members o e fun i => iff_of_false (zero i) (empty i)
  obtain rfl := Z.1.eq_of_same_members d v fun i => (suc i).trans (h i).symm
  apply fx.ext_l Z.1 fy
  intro k kw
  obtain ⟨i,_,ki⟩ := fx.2.1 k kw
  obtain ⟨j,_,kj⟩ := fy.2.1 k kw
  have eq : i = j := by
    rcases read k i ki with ⟨hi,ei⟩|⟨hi,ei⟩ <;> rcases law k j kj with ⟨hj,ej⟩|⟨hj,ej⟩
    · exact ei.trans ej.symm
    · exact (hj hi).elim
    · exact (hi hj).elim
    exact ei.trans ej.symm
  exact ⟨i,ki,eq.symm ▸ kj⟩

theorem gh_tiny_miss (hw : M.IsOmega w) (tu : M.TransitiveSet U)
    (ru : Rd_closed_d U) (wu : M.mem w U) (diag : GhTinyReal Z w U x)
    (hit : GhFixedHit (M:=M) U q x) : ¬ GhHfHeight Z w q := by
  intro height
  obtain ⟨k,kw,name⟩ := gh_tiny_hit Z hw tu ru wu hit height
  obtain ⟨o,d,empty,suc,fn,read⟩ := diag
  obtain ⟨v,_,kv⟩ := fn.2.1 k kw
  rcases read k v kv with ⟨⟨p,y,tag,dec,ko⟩,rfl⟩|⟨no,rfl⟩
  · obtain rfl := gh_tiny_name_unique Z hw name tag
    obtain rfl := gh_fixed_hit_unique Z hw tu ru wu hit ((gh_cut_decodes tu).mp dec)
    obtain rfl := (fn0_function_l K fn).1.2 k _ _ kv ko
    exact empty _ suc.predecessor_mem
  exact no ⟨q,x,name,(gh_cut_decodes tu).mpr hit,kv⟩

#print axioms gh_tiny_real_exists
#print axioms gh_tiny_real_unique
#print axioms gh_tiny_miss
end UltimateL.Intro.RankMarker
