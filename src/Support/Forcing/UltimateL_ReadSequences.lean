import UltimateL_BoundedHits

/-! # Reading actual sequences from a bounded piece of a generic

The same proof works with Q<δ and Col(ω,<δ). Given any actual
ω-sequence of members of a checked set X, it produces a *ground*
lookup table T and a cut β<δ such that a value is in the graph
exactly when some accepted p in Vβ witnesses the corresponding row
of T. The argument does not require X to have low rank.
-/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ P U X : M.Domain} {G : M.Domain → Prop}
    (ord : Cond_order_d M P U P) (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l ord Z g

set_predicate Decision / decision_m (P U b τ X n p) in M :=
  ⟪p ∈ P ∧ ((∃ y ∈ X, value_sat_l(P,U,P,b,τ,p,n,y)) ∨
    ∀ q ∈ P, (∃ y ∈ X, value_sat_l(P,U,P,b,τ,q,n,y)) → ¬ cmp_sat_l(P,U,P,p,q))⟫

include C ord in
theorem decision_rows (w b τ X : M.Domain) :
    ∃ F Y, M.IsSetFunctionFromTo I F w Y ∧ DenseRows (M:=M) P U F ∧
      ∀ n D, Rd_entry_d (M:=M) n D F → ∀ p, M.mem p D ↔ Decision (M:=M) P U b τ X n p := by
  obtainₛ Y, power := ⟪𝒫(P)⟫
  let ρ : Env M 5 := ⟨fun i => [P,U,b,τ,X].get i,fun _ => P⟩
  let φ : BinarySchema 5 := {code := closedₛ
    (.forallE (.iff (.mem .newest (.bound 1))
      (decision_m (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 2) .newest)))}
  have read n A : φ.denote ρ n A ↔ ∀ p, M.mem p A ↔ Decision (M:=M) P U b τ X n p := by
    simp only [φ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff,decision_sat_l Z.1]
    rfl
  obtain ⟨F,fn,law⟩ := ZFC.uniformize_formula_l I C φ ρ (X:=w) (Y:=Y) (by
    intro n _
    obtainₛ D,hD := ⟪p ∈ P | Decision(P,U,b,τ,X,n,p)⟫
    exact ⟨D,(power D).mpr (fun p hp => ((hD p).mp hp).1),(read n D).mpr
      (fun p => (hD p).trans ⟨And.right,fun h => ⟨h.1,h⟩⟩)⟩)
  refine ⟨F,Y,fn,?_,fun n D nD => (read _ _).mp (law n D nD)⟩
  intro n D nD
  have eq := (read _ _).mp (law n D nD)
  refine ⟨fun p hp => ((eq p).mp hp).1,fun p hp => ?_⟩
  by_cases neg : ∀ q, M.mem q P → (∃ y, M.mem y X ∧ Value_d M P U P b τ q n y) →
      ¬ Cmp_d M P U P p q
  · exact ⟨p,(eq p).mpr ⟨hp,Or.inr neg⟩,below_refl_l ord hp
      (fun e => KP.mem_irrefl_d (ZF.modelsKP Z) P (e ▸ hp))⟩
  · apply Classical.byContradiction
    intro no
    apply neg
    rintro q hq ⟨y,hy,v⟩ ⟨r,rp,rq⟩
    exact no ⟨r,(eq r).mpr ⟨rp.1,Or.inl ⟨y,hy,value_lower_l ord _ _ _ _ q r hq
      ⟨rp.1,rp.2.1,rq⟩ v⟩⟩,rp⟩

variable (e : FullMap M E) (ground : ∀ a, Gval_d M P U P G a (e.map a))
    (bounded : BoundedHits C w δ P U G)
include ord g ground bounded

theorem BoundedHits.decisions {b τ : M.Domain} (gb : G b)
    {a : E.Domain} (q : Qval_d M P U P G τ a)
    (fn : Fn0_d (M:=E) (e.map w) (e.map X) a) :
    ∃ β W, M.mem β δ ∧ V_d I β W ∧
      ∀ n, M.mem n w → ∃ p y, G p ∧ M.mem p W ∧ M.mem y X ∧ Value_d M P U P b τ p n y := by
  obtain ⟨k,cks,_,_⟩ := check_map_l ord Z g gb
  have eq : k = e.map :=
    funext fun x => (gval_check_map_l ord Z g gb k cks _ _).mp (ground x)
  subst k
  obtain ⟨F,Y,f,dense,law⟩ := decision_rows C ord w b τ X
  obtain ⟨β,W,hβ,rW,hit⟩ := bounded F Y f dense
  refine ⟨β,W,hβ,rW,fun n hn => ?_⟩
  obtain ⟨D,_,nD⟩ := f.2.2 n hn
  obtain ⟨p,gp,pD,pW⟩ := hit n D nD
  rcases ((law n D nD p).mp pD).2 with ⟨y,hy,v⟩ | neg
  · exact ⟨p,y,gp,pW,hy,v⟩
  · obtain ⟨y,hy,ny⟩ := fn.2.1 _ (e.mem.mpr hn)
    obtain ⟨v,hv,rfl⟩ := (e.full _ _).mp hy
    obtain ⟨r,gr,rv⟩ := (value_truth_l ord Z g gb e.map e.full cks q n v).mpr ny
    obtain ⟨t,gt,tp,tr⟩ := g.directed _ _ gp gr
    exact (neg r (g.proper _ gr).1 ⟨v,hv,rv⟩
      ⟨t,⟨(g.proper _ gt).1,(g.proper _ gt).2,tp⟩,tr⟩).elim

/-- A witness table for every member of the sequence graph. The
extra set Y is a ground bound allowing the same definition to be
formed by Separation in a second extension. -/
theorem BoundedHits.read {a : E.Domain}
    (fn : Fn0_d (M:=E) (e.map w) (e.map X) a) :
    ∃ β W Y T, M.mem β δ ∧ V_d I β W ∧
      ∀ z, E.mem z a ↔ ∃ p t, G p ∧ M.mem p W ∧ M.mem t Y ∧ Entry_d M p t T ∧ e.map t = z := by
  obtain ⟨b,gb⟩ := g.inhabited
  obtain ⟨k,cks,_,_⟩ := check_map_l ord Z g gb
  have eq : k = e.map :=
    funext fun x => (gval_check_map_l ord Z g gb k cks _ _).mp (ground x)
  subst k
  obtain ⟨τ,_,q⟩ := value_name_l a
  obtain ⟨β,W,hβ,rW,choose⟩ := bounded.decisions C ord g e ground gb q fn
  obtainₛ Y,prod := ⟪w × X⟫ using I
  obtainₛ S,prod' := ⟪P × Y⟫ using I
  obtainₛ T,hT := ⟪u ∈ S | ∃ p t s, kpair_sat_l(u,p,t) ∧ check_sat_l(b,t,s) ∧
    mem_force_sat_l(P,U,P,p,s,τ)⟫
  refine ⟨β,W,Y,T,hβ,rW,fun z => ⟨?_,?_⟩⟩
  · intro mem
    obtain ⟨i,hi,y,hy,code⟩ := fn.1 z mem
    obtain ⟨n,hn,rfl⟩ := (e.full _ _).mp hi
    obtain ⟨v,hv,rfl⟩ := (e.full _ _).mp hy
    obtain ⟨p,x,gp,pW,hx,val⟩ := choose n hn
    have nx := (value_truth_l ord Z g gb e.map e.full cks q n x).mp ⟨p,gp,val⟩
    have eqx := fn.2.2 (e.map n) (e.mem.mpr hn) (e.map x) (e.mem.mpr hx) (e.map v)
      (e.mem.mpr hv) nx ⟨z,code,mem⟩
    have ex := e.inj eqx
    subst v
    obtain ⟨t,s,kt,check,force⟩ := val
    have ht := (prod t).mpr ⟨n,hn,x,hx,kt⟩
    obtain ⟨u,ku⟩ := I.total p t
    have hu := (prod' u).mpr ⟨p,(g.proper _ gp).1,t,ht,ku⟩
    exact ⟨p,t,gp,pW,ht,⟨u,ku,(hT u).mpr ⟨hu,p,t,s,ku,check,force⟩⟩,
      kpair_unique_l E ZE.1 (image_kpair_l (N:=E) e.map e.full kt) code⟩
  · rintro ⟨p,t,gp,_,_,⟨u,ku,hu⟩,rfl⟩
    obtain ⟨_,r,v,s,kv,check,force⟩ := (hT u).mp hu
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ku kv
    exact (qval_mem_forcing_l ord Z g (cks _ _ check) q).mp ⟨p,gp,force⟩

end UltimateL.Sealing
