import UltimateL_WoodinGHPoolChart
import YesMetaZFC.SetTheory.InnerModel.OD.Order

/-! Canonical ordinal numbering of an OD set of OD elements.
Neither the elements nor the set have to be hereditarily OD. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω R θ D G T : M.Domain}

set_predicate GhPoolOrder / ghPoolOrder_m (D T) in M using J :=
  ⟪Formula.satisfies_isRelation_iff(T) ∧ ∀ x y, rd_entry0_sat_l(x,y,T) ↔
    x ∈ D ∧ y ∈ D ∧ Od_lt_d(x,y)⟫

include Z in
theorem gh_pool_order (hw : M.IsOmega ω) (od : Od_d D) (each : ∀ x, M.mem x D → Od_d x) :
    ∃ T, Od_d T ∧ M.IsSetCodedWellOrder J T D := by
  obtainₛ T,rel,read := ⟪x,y ∈ D | Od_lt_d(x,y)⟫ using J
  refine ⟨T,?_,?_⟩
  · let φ : UnarySchema 1 := ⟨closedₛ ghPoolOrder_m (.bound 1) .newest⟩
    let ρ : Env M 1 := ⟨fun _ => D,fun _ => D⟩
    apply gh_od_from_parameters Z hw φ ρ (fun _ => od)
    intro B
    have sat : φ.denote ρ B ↔ GhPoolOrder Z D B := by
      simp only [schema_eval,φ,ghPoolOrder_sat_l Z Z.1]
      rfl
    refine sat.trans ⟨?_,fun eq => eq.symm ▸ ⟨rel.1,read⟩⟩
    rintro ⟨br,b⟩
    exact br.eq_of_pairMember_iff Z.1 rel.1 (fun x y => (b x y).trans (read x y).symm)
  · refine ⟨⟨rel.1,⟨⟨fun x _ xx => od_lt_irrefl_l J Z x ((read x x).mp xx).2.2,?_⟩,?_⟩⟩,?_⟩
    · intro x xd y _ z zd xy yz
      exact (read x z).mpr ⟨xd,zd,od_lt_trans_l J Z ((read x y).mp xy).2.2 ((read y z).mp yz).2.2⟩
    · intro x xd y yd
      rcases od_lt_compare_l J Z (each x xd) (each y yd) with rfl|lt|gt
      · exact .inl (fun _ => Iff.rfl)
      · exact .inr (.inl ((read x y).mpr ⟨xd,yd,lt⟩))
      · exact .inr (.inr ((read y x).mpr ⟨yd,xd,gt⟩))
    · intro X sub ne
      obtain ⟨x,xx,least⟩ := od_lt_least_l J Z (fun y hy => each y (sub y hy)) ne
      refine ⟨x,xx,fun y yx => ?_⟩
      rcases least y yx with rfl|lt
      · exact .inl (fun _ => Iff.rfl)
      · exact .inr ((read x y).mpr ⟨sub x xx,sub y yx,lt⟩)

set_predicate GhPoolNumber / ghPoolNumber_m (D T F) in M using J :=
  ⟪Formula.satisfies_isWellOrderCollapseFunction_iff(F,T,D,D)⟫

include Z in
theorem gh_pool_numbering (hw : M.IsOmega ω) (od : Od_d D) (each : ∀ x, M.mem x D → Od_d x)
    (th : Theta J R θ) (fn : M.IsSetFunction J G)
    (onto : ∀ U, M.mem U D → ∃ z, M.mem z R ∧ Rd_entry_d z U G) :
    ∃ β F, M.mem β θ ∧ Od_d F ∧ M.IsSetBijectionFromTo J F D β := by
  obtain ⟨T,ot,order⟩ := gh_pool_order Z hw od each
  obtain ⟨β,type,_⟩ := ZF.wellOrderType_existsUnique Z J order
  have bo := type.isOrdinal Z J order
  obtain ⟨F,col,ran⟩ := type
  have ff : M.IsSetFunctionFromTo J F D β :=
    ⟨col.1,col.2.1,fun i hi => ((col.2.1 i).mp hi).imp
      fun x ix => ⟨(ran x).mpr ⟨i,ix⟩,ix⟩⟩
  refine ⟨β,F,?_,?_,⟨ff,col.isSetInjective Z J order⟩,fun i hi => ?_⟩
  · apply Classical.byContradiction
    intro no
    have sub : M.MemberSubset θ β := by
      rcases KP.ordinal_trichotomy_l K th.1 bo with eq|lt|gt
      · exact eq ▸ fun _ h => h
      · exact bo.transitive θ lt
      · exact (no gt).elim
    obtainₛ W,w := ⟪R ∪ θ⟫
    obtainₛ E,_er,read := ⟪x,i ∈ W | ∃ U ∈ D, rd_entry0_sat_l(x,U,G) ∧ rd_entry0_sat_l(U,i,F)⟫ using J
    apply gh_no_real_hit Z (D := E) th
    · intro i it
      obtain ⟨U,ui⟩ := (ran i).mp (sub i it)
      have ud := ff.input_mem_of_pairMember ui
      obtain ⟨r,rr,ru⟩ := onto U ud
      exact ⟨r,rr,(read r i).mpr ⟨(w r).mpr (.inl rr),(w i).mpr (.inr it),U,ud,ru,ui⟩⟩
    · intro r i j ri rj
      obtain ⟨_,_,_,_,ru,ui⟩ := (read r i).mp ri
      obtain ⟨_,_,_,_,rv,vj⟩ := (read r j).mp rj
      obtain rfl := fn.2 _ _ _ ru rv
      exact ff.1.2 _ _ _ ui vj
  · let φ : UnarySchema 2 := ⟨closedₛ ghPoolNumber_m (.bound 1) (.bound 2) .newest⟩
    let ρ : Env M 2 := ⟨fun i => [D,T].get i,fun _ => D⟩
    apply gh_od_from_parameters Z hw φ ρ (Fin.cases od (Fin.cases ot (fun i => i.elim0)))
    intro H
    have sat : φ.denote ρ H ↔ GhPoolNumber Z D T H := by
      simp only [schema_eval,φ,ghPoolNumber_sat_l Z Z.1]
      rfl
    refine sat.trans ⟨fun h => ?_,fun e => e.symm ▸ col⟩
    apply Structure.IsWellOrderCollapseFunction.eq_of_collapseValue_unique Z J order h col
    intro i hi a b ia ib
    obtain ⟨_,_,unique⟩ := ZF.wellOrderCollapseValue_existsUnique Z J order i hi
    exact (unique _ ia).trans (unique _ ib).symm
  · obtain ⟨x,xi⟩ := (ran i).mp hi
    exact ⟨x,ff.input_mem_of_pairMember xi,xi⟩

#print axioms gh_pool_order
#print axioms gh_pool_numbering
end UltimateL.Intro.RankMarker
