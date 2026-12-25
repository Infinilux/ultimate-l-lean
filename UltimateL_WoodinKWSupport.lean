import UltimateL_WoodinKWStage
import YesMetaZFC.SetTheory.Card.FiniteImage

/-! A bounded-support argument for the *internal* finite conditions.
No standardness of ω, regularity, or uncountable cofinality of δ. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 790000
open LargeCardinal Pmax

variable {N : Structure.{0}} (C : N.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP W)
variable (e : FullMap N M) {w Ω : M.Domain} (small : GhKWSmallPowers Z w Ω)

open UltimateL.Intro.WeakCollapse.OrdinaryTailProof
open UltimateL.Sealing.Levy UltimateL.Sealing.Levy.CheckedRows

set_predicate GhKWCell / ghKWCell_m (a i) in M :=
  ⟪∃ x y n, kpair0_sat_l(a,x,y) ∧ kpair0_sat_l(x,i,n)⟫

include C
theorem gh_kw_support {v δ K₀ Q T p : N.Domain} (hw : N.IsOmega v) (od : N.IsOrdinal δ)
    (wd : N.mem v δ) (hi : Levy W v δ K₀ Q T) (hp : N.mem p Q) :
    ∃ a,N.mem a δ ∧ ∀ {β K₁ B S}, N.IsOrdinal β → N.mem a β → Levy W v β K₁ B S → N.mem p B := by
  have zf := W
  obtain ⟨fn,values⟩ := (hi.conditions p).mp hp
  have typed a (ha : N.mem a p) : ∃ i, N.mem i δ ∧ GhKWCell (M:=N) a i := by
    obtain ⟨x,y,xy⟩ := fn.1.1.1 a ha
    obtain ⟨i,iv,n,_,xn,_⟩ := values x y ⟨a,xy,ha⟩
    exact ⟨i,iv,x,y,n,xy,xn⟩
  have uniq a i k (u : GhKWCell (M:=N) a i) (v : GhKWCell (M:=N) a k) : i=k := by
    obtain ⟨x,y,n,ax,xi⟩ := u
    obtain ⟨z,s,m,az,zk⟩ := v
    obtain ⟨rfl,_⟩ := kpair_injective_l N ax az
    exact (kpair_injective_l N xi zk).1
  obtainₛ X,xx := ⟪i ∈ δ | ∃ a ∈ p, GhKWCell(a,i)⟫
  let φ : BinarySchema 0 := ⟨closedₛ ghKWCell_m (.bound 1) .newest⟩
  let ρ : Env N 0 := ⟨fun i => Fin.elim0 i,fun _ => δ⟩
  have sat x y : φ.denote ρ x y ↔ GhKWCell (M:=N) x y := by
    simp only [φ,schema_eval,ghKWCell_sat_l W.1]
    rfl
  have ft : Finite_d I v X := by
    apply ZF.finite_defined_image_l I W hw fn.2 φ ρ
    · intro a ha
      obtain ⟨i,_,h⟩ := typed a ha
      exact ⟨i,(sat a i).mpr h⟩
    · intro a _ i k hi hk
      exact uniq a i k ((sat a i).mp hi) ((sat a k).mp hk)
    · intro i
      constructor
      · intro ix
        obtain ⟨_,a,ha,h⟩ := (xx i).mp ix
        exact ⟨a,ha,(sat a i).mpr h⟩
      · rintro ⟨a,ha,h⟩
        have hi := (sat a i).mp h
        obtain ⟨k,kd,hk⟩ := typed a ha
        exact (xx i).mpr ⟨uniq a k i hk hi ▸ kd,a,ha,hi⟩
  have bound : ∃ a,N.mem a δ ∧ ∀ i, N.mem i X → N.mem i a ∨ i = a := by
    by_cases h : ∃ i,N.mem i X
    · obtain ⟨a,ax,b⟩ := ZF.finite_max_l I W hw od ft (fun i hi => ((xx i).mp hi).1) h
      exact ⟨a,((xx a).mp ax).1,b⟩
    · exact ⟨v,wd,fun i ix => (h ⟨i,ix⟩).elim⟩
  obtain ⟨a,ad,boundX⟩ := bound
  refine ⟨a,ad,?_⟩
  intro β K₁ B S ob ab lo
  have val : LevyValues v β p := by
    rintro x y ⟨r,xy,rp⟩
    obtain ⟨i,id,n,nw,xn,yi⟩ := values x y ⟨r,xy,rp⟩
    have ix := (xx i).mpr ⟨id,r,rp,x,y,n,xy,xn⟩
    exact ⟨i,(boundX i ix).elim (ob.transitive a ab i) (fun eq => eq.symm ▸ ab),n,nw,xn,yi⟩
  refine (lo.conditions p).mpr ⟨⟨⟨fn.1.1,?_⟩,fn.2⟩,val⟩
  intro x y xy
  obtain ⟨i,ib,n,nw,xn,yi⟩ := val x y xy
  exact ⟨(lo.positions x).mpr ⟨i,ib,n,nw,xn⟩,ob.transitive i ib y yi⟩

#print axioms gh_kw_support
end UltimateL.Intro.RankMarker
