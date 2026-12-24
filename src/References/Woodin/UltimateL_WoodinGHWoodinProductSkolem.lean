import YesMetaZFC.SetTheory.InnerModel.HOD.Parameters
import YesMetaZFC.SetTheory.InnerModel.OD.Minimum
import YesMetaZFC.SetTheory.Collection

/-! # Uniform existential representatives in the product of varying relative HODs

Woodin 1.63 uses all *internal* functions in the product of the
HOD(U,X,σ). It is not legitimate to use ambient AC to choose one witness
from each row. Instead, in each row choose the least relative-OD ordinal
which denotes a successful witness. The parameter used for OD is the
parameter of that very row and is allowed to vary with σ. The resulting
function is constructed in the original ZF model, not just externally. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {I P F T Y : M.Domain}

set_predicate LeastRowWitness / leastRowWitness_m (F T i x) in M using J :=
  ⟪∃ p k, rd_entry0_sat_l(i,p,F) ∧ rd_entry0_sat_l(i,x,T) ∧ Ob_eval_d(k,p,x) ∧
    ∀ j ∈ k, ∀ y, Ob_eval_d(j,p,y) → ¬ rd_entry0_sat_l(i,y,T)⟫

private theorem code_is_ordinal {p k x : M.Domain} (h : Ob_eval_d J k p x) :
    M.IsOrdinal k := h.elim fun _ t => od_eval_ordinal_l J Z t.1

private theorem least_exists {i p x : M.Domain}
    (ip : Rd_entry_d i p F) (h : Ob_d p x) (ix : Rd_entry_d i x T) :
    ∃ y, LeastRowWitness Z F T i y := by
  obtain ⟨k,hk⟩ := (ob_code_l J Z).mp h
  let ψ : UnarySchema 3 := ⟨closedₛ .existsE (.conj
    (ob_eval_m (.bound 1) (.bound 2) .newest)
    (rd_entry0_m (.bound 3) .newest (.bound 4)))⟩
  let η : Env M 3 := ⟨fun n => [p,i,T].get n,fun _ => i⟩
  have law q : ψ.denote η q ↔ ∃ y, Ob_eval_d J q p y ∧ Rd_entry_d i y T := by
    simp only [ψ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      ob_eval_sat_l J Z.1,rd_entry0_sat_l Z.1]
    rfl
  obtain ⟨q,_,hit,least⟩ := ZF.ordinal_min_l Z ψ η (code_is_ordinal Z hk) ((law k).mpr ⟨x,hk,ix⟩)
  obtain ⟨y,yq,iy⟩ := (law q).mp hit
  exact ⟨y,p,q,ip,iy,yq,fun j jq t jt it => least j jq ((law j).mpr ⟨t,jt,it⟩)⟩

private theorem least_unique (params : Fn0_d I P F) {i x y : M.Domain}
    (h : LeastRowWitness Z F T i x) (g : LeastRowWitness Z F T i y) : x=y := by
  obtain ⟨p,k,ip,ix,kx,first⟩ := h
  obtain ⟨p',l,ip',iy,ly,first'⟩ := g
  obtain rfl := (fn0_function_l K params).1.2 i p p' ip ip'
  rcases KP.ordinal_trichotomy_l K (code_is_ordinal Z kx) (code_is_ordinal Z ly) with eq|lt|gt
  · exact ob_eval_unique_l J Z (eq ▸ kx) ly
  · exact (first' k lt x kx ix).elim
  · exact (first l gt y ly iy).elim

/-- A family of parameters and a witness relation are actual sets in the
ambient ZF model. The rows need *not* be OD. Only existence of one OD witness
in each row is used. A single internal representative works on all rows. -/
theorem varying_od_witnesses (params : Fn0_d I P F)
    (total : ∀ i, M.mem i I → ∃ p x, Rd_entry_d i p F ∧ Ob_d p x ∧ Rd_entry_d i x T) :
    ∃ C g, Fn0_d I C g ∧
      (∀ i x, Rd_entry_d i x g ↔ M.mem i I ∧ LeastRowWitness Z F T i x) ∧
      ∀ i x, Rd_entry_d i x g → Rd_entry_d i x T := by
  have choose i (hi : M.mem i I) : ∃ y, LeastRowWitness Z F T i y := by
    obtain ⟨p,x,ip,xp,it⟩ := total i hi
    exact least_exists Z ip xp it
  let ψ : BinarySchema 2 := ⟨closedₛ leastRowWitness_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let η : Env M 2 := ⟨fun n => [F,T].get n,fun _ => I⟩
  have law i x : ψ.denote η i x ↔ LeastRowWitness Z F T i x := by
    simp only [ψ,schema_eval,leastRowWitness_sat_l Z Z.1]
    rfl
  obtain ⟨C,ch⟩ := ZF.collection_exists_d Z ψ η I
    (fun i hi => (choose i hi).imp fun y t => (law i y).mpr t)
  obtain ⟨g,gf,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z J ψ η
    (fun i hi => (choose i hi).imp fun y t => (law i y).mpr t)
    (fun i _ x y hx hy => least_unique Z params ((law i x).mp hx) ((law i y).mp hy))
    (target:=C) (by
      intro i x hi hx
      obtain ⟨y,yc,hy⟩ := ch i hi
      exact (least_unique Z params ((law i x).mp hx) ((law i y).mp hy)).symm ▸ yc)
  have exact_read i x := (read i x).trans (and_congr_right fun _ => law i x)
  refine ⟨C,g,fn0_of_function_l K gf,exact_read,?_⟩
  intro i x ix
  obtain ⟨p,k,_,t,_,_⟩ := ((exact_read i x).mp ix).2
  exact t

include Z in
/-- The existential step for an arbitrary *definable* family of local
relative-HOD witness tests. The test may already include the condition that
its witness belongs to HOD of the local parameter. Only locally possible
witnesses are used; there is no predetermined bound on their ranks. -/
theorem varying_hod_schema (params : Fn0_d I P F) {k : Nat}
    (ψ : BinarySchema k) (η : Env M k)
    (total : ∀ i, M.mem i I → ∃ x, ψ.denote η i x)
    (inHod : ∀ i, M.mem i I → ∀ p, Rd_entry_d i p F → ∀ x,
      ψ.denote η i x → Hb_d p x) :
    ∃ C g, Fn0_d I C g ∧ ∀ i x, Rd_entry_d i x g →
      ψ.denote η i x ∧ ∀ p, Rd_entry_d i p F → Hb_d p x := by
  obtain ⟨Y,collect⟩ := ZF.collection_exists_d Z ψ η I total
  obtainₛ W,cup := ⟪I ∪ Y⟫
  obtain ⟨T,_,law⟩ := ZF.exists_setRelationOn_of_denote Z J ψ η W
  obtain ⟨C,g,gf,_,read⟩ := varying_od_witnesses Z params (T:=T) (by
    intro i hi
    obtain ⟨p,_,ip⟩ := params.2.1 i hi
    obtain ⟨x,xy,hx⟩ := collect i hi
    have ob := oa_bracket_l.mp (ha_oa_l (inHod i hi p ip x hx))
    exact ⟨p,x,ip,ob,(law i x).mpr ⟨(cup i).mpr (.inl hi),(cup x).mpr (.inr xy),hx⟩⟩)
  refine ⟨C,g,gf,?_⟩
  intro i x ix
  have hx := ((law i x).mp (read i x ix)).2.2
  exact ⟨hx,fun p ip => inHod i (gf.bound_l ix).1 p ip x hx⟩

#print axioms varying_od_witnesses
#print axioms varying_hod_schema
end UltimateL.Intro.RankMarker.WoodinProduct
