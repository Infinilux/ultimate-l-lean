import YesMetaZFC.SetTheory.OrdinalChoice
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureOrdinalQuotient

/-! # Density and real-induced filters in the product of the local ordinal labels

This is the ordinal-label part of Woodin 1.63 (2.2). All sections, including a
counterexample to local density, are internal *set functions of the original ZF
model*. No choice of one witness in each local HOD and no object-level choice
axiom is used. Density is tested modulo the fine filter, not coordinatewise by
definition. The local Boolean algebras need not share an order or a carrier.

This module does not assert that a locally generic real already has an
ultraproduct extension, nor does it assume correctness of the final forcing
factor or a scale. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {I U κ B O E H : M.Domain}

/-- A set of coordinates in the ultrafilter witnesses an assertion.
We do not assume that every externally described set of coordinates belongs to M. -/
def Almost (U : M.Domain) (P : M.Domain → Prop) : Prop :=
  ∃ A, M.mem A U ∧ ∀ i, M.mem i A → P i

private theorem almost_mono {P Q : M.Domain → Prop} (h : Almost U P)
    (m : ∀ i, P i → Q i) : Almost U Q :=
  let ⟨A,u,t⟩ := h
  ⟨A,u,fun i hi => m i (t i hi)⟩

private theorem almost_and {P Q : M.Domain → Prop}
    (u : IsFilter_d (ℳ := M) I U) (p : Almost U P) (q : Almost U Q) :
    Almost U (fun i => P i ∧ Q i) := by
  obtain ⟨A,au,hA⟩ := p
  obtain ⟨D,du,hD⟩ := q
  obtain ⟨C,cu,ca,cd⟩ := u.2.2.2 A D au du
  exact ⟨C,cu,fun i hi => ⟨hA i (ca i hi),hD i (cd i hi)⟩⟩

/-- Sections of the fibre system represented by an internal set relation
(i,p) ∈ B. Ordinal labels allow fibres of different cardinalities. -/
def InRow (U B f : M.Domain) : Prop :=
  Almost U (fun i => ∃ p, Rd_entry_d i p f ∧ Rd_entry_d i p B)

/-- O names the order of each fibre: below means stronger. -/
set_predicate Below / below_m (O i q p) in M :=
  ⟪∃ o, rd_entry0_sat_l(i,o,O) ∧ rd_entry0_sat_l(q,p,o)⟫

def Refines (U O f g : M.Domain) : Prop :=
  Almost U (fun i => ∃ q p, Rd_entry_d i q f ∧ Rd_entry_d i p g ∧ Below O i q p)

set_predicate LocallyDense / locallyDense_m (κ B O E i) in M :=
  ⟪∀ p ∈ κ, rd_entry0_sat_l(i,p,B) → ∃ q ∈ κ,
    rd_entry0_sat_l(i,q,B) ∧ rd_entry0_sat_l(i,q,E) ∧ Below(O,i,q,p)⟫

/-- Test density in the reduced product, with all internally available
representative functions, rather than assuming that it holds on large sets. -/
def Dense (I U κ B O E : M.Domain) : Prop :=
  ∀ f, Fn0_d I κ f → InRow U B f → ∃ g, Fn0_d I κ g ∧
    InRow U B g ∧ InRow U E g ∧ Refines U O g f

include Z in
/-- The ordinal selector doing the work here is internal to M; the large set
can be an arbitrary member of U. -/
private theorem choose_rows (ord : M.IsOrdinal κ) (ne : ∃ p, M.mem p κ)
    {A T : M.Domain} (hit : ∀ i, M.mem i A → ∃ p, M.mem p κ ∧ Rd_entry_d i p T) :
    ∃ f, Fn0_d I κ f ∧ ∀ i, M.mem i A → ∀ p, Rd_entry_d i p f → Rd_entry_d i p T :=
by
  let φ : BinarySchema 3 := ⟨closedₛ .conj (.mem .newest (.bound 2))
    (.imp (.mem (.bound 1) (.bound 3)) (rd_entry0_m (.bound 1) .newest (.bound 4)))⟩
  let η : Env M 3 := ⟨fun n => [κ,A,T].get n,fun _ => I⟩
  have law i p : φ.denote η i p ↔ M.mem p κ ∧ (M.mem i A → Rd_entry_d i p T) := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_imp_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain ⟨f,ff,r⟩ := ZF.ordinal_uniformize_l Z φ η (D:=I) ord (fun i _ => by
    by_cases h : M.mem i A
    · obtain ⟨p,pk,ip⟩ := hit i h
      exact ⟨p,(law i p).mpr ⟨pk,fun _ => ip⟩⟩
    · obtain ⟨p,pk⟩ := ne
      exact ⟨p,(law i p).mpr ⟨pk,fun t => (h t).elim⟩⟩)
    (fun i p _ v => ((law i p).mp v).1)
  exact ⟨f,ff,fun i h p ip => ((law i p).mp (r i p ip)).2 h⟩

include Z in
/-- Łoś's density test for actual M-internal representatives. In the reverse
direction, if the local failure set is measure one, its least bad condition
at each coordinate is an internal counterexample to product density. -/
theorem dense_iff (u : Maximal_d (ℳ := M) I U) (ord : M.IsOrdinal κ)
    (ne : ∃ p, M.mem p κ) :
    Dense I U κ B O E ↔ Almost U (LocallyDense κ B O E) := by
  obtainₛ W,cup := ⟪I ∪ κ⟫
  constructor
  · intro d
    obtainₛ G,good := ⟪i ∈ I | LocallyDense(κ,B,O,E,i)⟫
    by_cases gu : M.mem G U
    · exact ⟨G,gu,fun i h => ((good i).mp h).2⟩
    obtainₛ N,bad := ⟪i ∈ I | i ∉ G⟫
    obtain ⟨P,pow⟩ := ZF.exists_powerSet Z I
    have nu := (maximal_decides_d K pow u (fun i h => ((good i).mp h).1) bad).resolve_left gu
    obtainₛ T,_rel,test := ⟪i,p ∈ W | rd_entry0_sat_l(i,p,B) ∧
      ¬ ∃ q ∈ κ, rd_entry0_sat_l(i,q,B) ∧ rd_entry0_sat_l(i,q,E) ∧ Below(O,i,q,p)⟫ using J
    have badPoint i (hi : M.mem i N) : ∃ p, M.mem p κ ∧ Rd_entry_d i p T := by
      obtain ⟨ii,ng⟩ := (bad i).mp hi
      have h : ¬ LocallyDense κ B O E i := fun t => ng ((good i).mpr ⟨ii,t⟩)
      change ¬ (∀ p, M.mem p κ → Rd_entry_d i p B → ∃ q, M.mem q κ ∧
        Rd_entry_d i q B ∧ Rd_entry_d i q E ∧ Below O i q p) at h
      apply Classical.byContradiction
      intro no
      apply h
      intro p pk pb
      apply Classical.byContradiction
      intro none
      exact no ⟨p,pk,(test i p).mpr ⟨(cup i).mpr (.inl ii),(cup p).mpr (.inr pk),pb,none⟩⟩
    obtain ⟨f,ff,read⟩ := choose_rows (I := I) Z ord ne badPoint
    have fb : InRow U B f := by
      refine ⟨N,nu,fun i hi => ?_⟩
      obtain ⟨p,_,ip⟩ := ff.2.1 i ((bad i).mp hi).1
      exact ⟨p,ip,((test i p).mp (read i hi p ip)).2.2.1⟩
    obtain ⟨g,gf,gb,ge,gf'⟩ := d f ff fb
    have nb : Almost U (fun i => M.mem i N) := ⟨N,nu,fun _ hi => hi⟩
    obtain ⟨A,au,hA⟩ := almost_and u.1 nb (almost_and u.1 gb (almost_and u.1 ge gf'))
    obtain ⟨i,ia⟩ := u.2.1 A au
    obtain ⟨iN,⟨q,iq,qb⟩,⟨q',iq',qe⟩,q'',p,iq'',ip,qp⟩ := hA i ia
    obtain rfl := (fn0_function_l K gf).1.2 _ _ _ iq iq'
    obtain rfl := (fn0_function_l K gf).1.2 _ _ _ iq iq''
    exact False.elim (((test i p).mp (read i iN p ip)).2.2.2
      ⟨q,(gf.bound_l iq).2,qb,qe,qp⟩)
  · intro localDense f ff fb
    obtain ⟨A,au,good⟩ := almost_and u.1 localDense fb
    obtainₛ T,_rel,test := ⟪i,q ∈ W | rd_entry0_sat_l(i,q,B) ∧ rd_entry0_sat_l(i,q,E) ∧
      ∃ p, rd_entry0_sat_l(i,p,f) ∧ Below(O,i,q,p)⟫ using J
    have point i (hi : M.mem i A) : ∃ q, M.mem q κ ∧ Rd_entry_d i q T := by
      obtain ⟨dense,p,ip,pb⟩ := good i hi
      obtain ⟨q,qk,qb,qe,qp⟩ := dense p (ff.bound_l ip).2 pb
      exact ⟨q,qk,(test i q).mpr ⟨(cup i).mpr (.inl (u.1.1 A au i hi)),
        (cup q).mpr (.inr qk),qb,qe,p,ip,qp⟩⟩
    obtain ⟨g,gf,read⟩ := choose_rows (I := I) Z ord ne point
    have allRows i (hi : M.mem i A) : ∃ q, Rd_entry_d i q g ∧ Rd_entry_d i q B ∧
        Rd_entry_d i q E ∧ ∃ p, Rd_entry_d i p f ∧ Below O i q p := by
      obtain ⟨q,_,iq⟩ := gf.2.1 i (u.1.1 A au i hi)
      exact ⟨q,iq,((test i q).mp (read i hi q iq)).2.2⟩
    refine ⟨g,gf,⟨A,au,?_⟩,⟨A,au,?_⟩,⟨A,au,?_⟩⟩
    · intro i hi
      obtain ⟨q,iq,qb,_⟩ := allRows i hi
      exact ⟨q,iq,qb⟩
    · intro i hi
      obtain ⟨q,iq,_,qe,_⟩ := allRows i hi
      exact ⟨q,iq,qe⟩
    · intro i hi
      obtain ⟨q,iq,_,_,p,ip,qp⟩ := allRows i hi
      exact ⟨q,p,iq,ip,qp⟩

include Z in
/-- For the real-induced row filter H, local genericity is only used on a
measure-one set, namely the indices containing the given real in Woodin's
application. Every *internally represented* dense set E in the product has
a single actual representative meeting H and E, not merely unrelated choices
on the individual coordinates. -/
theorem generic_hit (u : Maximal_d (ℳ := M) I U) (ord : M.IsOrdinal κ)
    (ne : ∃ p, M.mem p κ)
    (h : Almost U fun i => LocallyDense κ B O E i →
      ∃ q, M.mem q κ ∧ Rd_entry_d i q B ∧ Rd_entry_d i q E ∧ Rd_entry_d i q H)
    (dense : Dense I U κ B O E) :
    ∃ g, Fn0_d I κ g ∧ InRow U B g ∧ InRow U E g ∧ InRow U H g := by
  have ld := (dense_iff Z u ord ne).mp dense
  obtain ⟨A,au,both⟩ := almost_and u.1 ld h
  obtainₛ W,cup := ⟪I ∪ κ⟫
  obtainₛ T,_rel,read := ⟪i,p ∈ W | rd_entry0_sat_l(i,p,B) ∧
    rd_entry0_sat_l(i,p,E) ∧ rd_entry0_sat_l(i,p,H)⟫ using J
  have point i (hi : M.mem i A) : ∃ p, M.mem p κ ∧ Rd_entry_d i p T := by
    obtain ⟨p,pk,pb,pe,ph⟩ := (both i hi).2 (both i hi).1
    exact ⟨p,pk,(read i p).mpr ⟨(cup i).mpr (.inl (u.1.1 A au i hi)),
      (cup p).mpr (.inr pk),pb,pe,ph⟩⟩
  obtain ⟨g,gf,pick⟩ := choose_rows (I := I) Z ord ne point
  have allHit i (hi : M.mem i A) : ∃ p, Rd_entry_d i p g ∧ Rd_entry_d i p B ∧
      Rd_entry_d i p E ∧ Rd_entry_d i p H := by
    obtain ⟨p,_,ip⟩ := gf.2.1 i (u.1.1 A au i hi)
    exact ⟨p,ip,((read i p).mp (pick i hi p ip)).2.2⟩
  refine ⟨g,gf,⟨A,au,?_⟩,⟨A,au,?_⟩,⟨A,au,?_⟩⟩
  · intro i hi
    obtain ⟨p,ip,pb,_⟩ := allHit i hi
    exact ⟨p,ip,pb⟩
  · intro i hi
    obtain ⟨p,ip,_,pe,_⟩ := allHit i hi
    exact ⟨p,ip,pe⟩
  · intro i hi
    obtain ⟨p,ip,_,_,ph⟩ := allHit i hi
    exact ⟨p,ip,ph⟩

#print axioms dense_iff
#print axioms generic_hit
end UltimateL.Intro.RankMarker.WoodinProduct
