import UltimateL_WoodinGHNormHullGlue

/-! Inside the actual Jensen successor, a real-named seed generates a
real-named hull under any genuine bounded collection of single-valued
partial binary operations with internal natural labels. The result is
a pair of actual sets belonging to the successor. The construction is a
single bounded separation on finite certificates, not replacement in U. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 2000000

private set_predicate HullGraphRow / hullGraphRow_m (w R f g e L B D T FS DD keys K P stock q) in M :=
  ⟪∃ r ∈ R, ∃ y ∈ D, kpair0_sat_l(q,r,y) ∧ ∃ E ∈ stock, ∃ l ∈ w,
    GhNormDagValid(w,R,f,g,e,L,B,D,T,FS,DD,keys,K,P,E) ∧ GhNormDagNode(P,E,l,r,y)⟫

private theorem hull_graph_delta {n} (w R f g e L B D T FS DD keys K P stock q : Term n) :
    (hullGraphRow_m w R f g e L B D T FS DD keys K P stock q).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .conj (kpair0_delta_l ..) <| .existsMem _ <| .existsMem _ <|
  .conj (gh_norm_dag_valid_delta ..) (gh_norm_dag_node_delta ..)

namespace GhNormTermData
variable (P : GhNormTermData M)

def Stored (U : M.Domain) : Prop := ∀ x, x ∈
    [P.w,P.reals,P.f,P.g,P.zero,P.leaf,P.fork,P.base,P.seed,P.seedNames,P.dataPairs,P.keys,P.ops,P.namePairs] → M.mem x U

structure ClosedNames (H G : M.Domain) : Prop where
  range : ∀ y, M.mem y H ↔ ∃ r, Rd_entry_d r y G
  dom : ∀ r y, Rd_entry_d r y G → M.mem r P.reals
  function : M.IsSetFunction J G
  names : GhNormPartialNames (M:=M) P.reals H G
  subset : M.MemberSubset H P.base
  keeps : M.MemberSubset P.seed H
  applies : ∀ i a b y, M.mem i P.w → M.mem a H → M.mem b H → M.mem y P.base → P.Apply i a b y → M.mem y H

variable {P}
include Z in
theorem named_hull {V U : M.Domain} (ok : P.Correct Z) (tv : M.TransitiveSet V) (rud : Rd_closed_d V)
    (wv : M.MemberSubset P.w V) (step : Jh_step_d V U) (stored : P.Stored U) :
    ∃ H G, M.mem H U ∧ M.mem G U ∧ P.ClosedNames Z H G := by
  have ur := (jh_step_spec_l K₁ step).1
  have wu : M.mem P.w U := stored P.w (by simp)
  have pu : M.mem P.namePairs U := stored P.namePairs (by simp)
  obtain ⟨B,bu,nodes⟩ := gh_club_product Z ur wu pu
  obtain ⟨stock,cu,fits⟩ := gh_norm_successor_finite_proof_stock Z ok.real.1 tv rud wv wu step bu
  let φ : Delta0UnarySchema 15 := {
    code := closedₛ hullGraphRow_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12)
      (.bound 13) (.bound 14) (.bound 15) .newest
    delta0 := deltaₛ hull_graph_delta .. }
  let pars := [P.w,P.reals,P.f,P.g,P.zero,P.leaf,P.fork,P.base,P.seed,P.seedNames,P.dataPairs,P.keys,P.ops,P.namePairs]
  let ρ : Env M 15 := ⟨fun i=>(pars++[stock]).get i,fun _=>P.w⟩
  have inside (i) : M.mem (ρ.bound i) U := by
    have mem : (pars++[stock]).get i ∈ pars++[stock] := List.get_mem (l:=pars++[stock]) i
    rcases List.mem_append.mp mem with h|h
    · exact stored _ h
    · obtain h := List.mem_singleton.mp h
      change M.mem ((pars++[stock]).get i) U
      rw [h];exact cu
  obtain ⟨G,gu,cuts⟩ := gh_norm_successor_separation Z tv step pu φ ρ inside
  have cut q : M.mem q G ↔ M.mem q P.namePairs ∧ HullGraphRow (M:=M) P.w P.reals P.f P.g P.zero P.leaf P.fork
      P.base P.seed P.seedNames P.dataPairs P.keys P.ops P.namePairs stock q := by
    rw [cuts];simp only [φ,schema_eval,hullGraphRow_sat_l Z.1];rfl
  have read r y : Rd_entry_d r y G ↔ P.Derives Z B r y := by
    constructor
    · rintro ⟨q,p,qg⟩
      obtain ⟨_,r',rr,y',yd,p',E,et,l,lw,ver,nd⟩ := (cut q).mp qg
      obtain ⟨rfl,rfl⟩ := J.injective p p'
      have ef := (fits E).mp et
      exact ⟨rr,yd,E,l,ef.1,ef.2,ver,lw,nd⟩
    · rintro ⟨rr,yd,E,l,eb,fe,ver,lw,nd⟩
      obtain ⟨q,p⟩ := J.total r y
      exact ⟨q,p,(cut q).mpr ⟨(ok.product q).mpr ⟨r,rr,y,yd,p⟩,r,rr,y,yd,p,E,(fits E).mpr ⟨eb,fe⟩,l,lw,ver,nd⟩⟩
  have single r a b (ra : Rd_entry_d r a G) (rb : Rd_entry_d r b G) : a=b := by
    obtain ⟨rr,ad,E,l,_,_,ve,lw,ea⟩ := (read r a).mp ra
    obtain ⟨_,bd,F,k,_,_,vf,kw,fb⟩ := (read r b).mp rb
    exact read_unique Z ok ve vf lw kw rr ad bd ea fb
  obtain ⟨H,hu,rng⟩ := ur.exists_l K .range gu gu gu
  have range y : M.mem y H ↔ ∃ r, Rd_entry_d r y G := rng y
  refine ⟨H,G,hu,gu,⟨range,fun r y h=>((read r y).mp h).1,⟨?_,single⟩,?_,?_,?_,?_⟩⟩
  · intro q qg
    obtain ⟨r,_,y,_,pc⟩ := (ok.product q).mp ((cut q).mp qg).1
    exact ⟨r,y,pc⟩
  · exact ⟨fun y yh=>((range y).mp yh).imp (fun r h=>⟨((read r y).mp h).1,h⟩),
      fun r _ a _ b _ ra rb=>(gh_norm_obj_eq Z).mpr (single r a b ra rb)⟩
  · intro y yh
    obtain ⟨r,h⟩ := (range y).mp yh
    exact ((read r y).mp h).2.1
  · intro y ys
    obtain ⟨r,ry⟩ := derive_leaf Z ok nodes ys
    exact (range y).mpr ⟨r,(read r y).mpr ry⟩
  · intro i a b y iw ah bh yd op
    obtain ⟨r,ra⟩ := (range a).mp ah
    obtain ⟨s,sb⟩ := (range b).mp bh
    obtain ⟨t,ty⟩ := derive_fork Z ok nodes ((read r a).mp ra) ((read s b).mp sb) iw yd op
    exact (range y).mpr ⟨t,(read t y).mpr ty⟩

end GhNormTermData
#print axioms GhNormTermData.named_hull
end UltimateL.Intro.RankMarker
