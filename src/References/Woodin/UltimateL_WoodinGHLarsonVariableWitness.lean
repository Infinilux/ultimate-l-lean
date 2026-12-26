import UltimateL_WoodinGHLarsonAtomicQuotient

/-! Bounded witness selection for the address quotient. An arbitrary
actual witness relation on a coordinate and an address is allowed:
choose the least internal ordinal witness, and use the bound's fixed
default only at failed coordinates. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhVarWitness / ghVarWitness_m (V T d a) in M :=
  ⟪∃ Y, rd_entry0_sat_l(d,Y,V) ∧ a ∈ Y ∧ rd_entry0_sat_l(d,a,T)⟫

set_predicate GhVarWitnessLeast / ghVarWitnessLeast_m (V T d a) in M :=
  ⟪GhVarWitness(V,T,d,a) ∧ ∀ b ∈ a, ¬ GhVarWitness(V,T,d,b)⟫

private set_predicate GhVarWitnessZeroEq / ghVarWitnessZeroEq_m (a z) in M :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(a,z)⟫

set_predicate GhVarWitnessValue / ghVarWitnessValue_m (V T z d a) in M :=
  ⟪GhVarWitnessLeast(V,T,d,a) ∨ (¬ ∃ b, GhVarWitness(V,T,d,b)) ∧ GhVarWitnessZeroEq(a,z)⟫

include Z in
private theorem s_var_min_exists {D W V T d Y : M.Domain} (vf : Fn0_d D W V)
    (dY : Rd_entry_d d Y V) (ord : M.IsOrdinal Y)
    (hit : ∃ a, GhVarWitness (M:=M) V T d a) :
    ∃ a, M.mem a Y ∧ GhVarWitnessLeast (M:=M) V T d a := by
  have spec a : GhVarWitness (M:=M) V T d a ↔ M.mem a Y ∧ Rd_entry_d d a T := by
    constructor
    · rintro ⟨Y',dY',aY',da⟩
      exact ⟨(fn0_function_l K vf).1.2 d Y' Y dY' dY ▸ aY',da⟩
    · rintro ⟨aY,da⟩
      exact ⟨Y,dY,aY,da⟩
  obtainₛ A,cut := ⟪a ∈ Y | rd_entry0_sat_l(d,a,T)⟫
  obtain ⟨b,hb⟩ := hit
  obtain ⟨a,aa,first⟩ := ord.wellOrder.least A (fun x xa => ((cut x).mp xa).1)
    ⟨b,(cut b).mpr ((spec b).mp hb)⟩
  have aY := ((cut a).mp aa).1
  refine ⟨a,aY,(spec a).mpr ((cut a).mp aa),fun b ba hb => ?_⟩
  obtain ⟨bY,db⟩ := (spec b).mp hb
  rcases first b ((cut b).mpr ⟨bY,db⟩) with e|ab
  · exact KP.mem_irrefl_d K a ((Z.1.eq_of_same_members a b e).symm ▸ ba)
  · exact KP.mem_irrefl_d K a ((ord.mem aY).transitive b ba a ab)

include Z in
theorem gh_var_witness_selector {D W V κ z T : M.Domain}
    (bounds : GhVarAddressBound (M:=M) D W V κ z)
    (ord : ∀ d Y, Rd_entry_d d Y V → M.IsOrdinal Y) :
    ∃ g, Fn0_d D κ g ∧ GhVarAddressEvery (M:=M) D V g ∧
      ∀ d a, Rd_entry_d d a g → GhVarWitnessValue (M:=M) V T z d a := by
  obtainₛ (point) g,gf,read := ⟪d ∈ D ↦ a ∈ κ | GhVarWitnessValue(V,T,z,d,a)⟫ using J
  case value =>
    intro d dd
    obtain ⟨Y,_,dY⟩ := bounds.functions.2.1 d dd
    by_cases ex : ∃ a, GhVarWitness (M:=M) V T d a
    · obtain ⟨a,aY,ha⟩ := s_var_min_exists Z bounds.functions dY (ord d Y dY) ex
      refine ⟨a,bounds.bound d Y dY a aY,.inl ha,?_⟩
      intro b hb
      obtain ⟨h,least⟩ := hb.resolve_right (fun h => h.1 ex)
      have bh := h
      obtain ⟨Y',dY',bY',_⟩ := bh
      have bY : M.mem b Y := (fn0_function_l K bounds.functions).1.2 d Y' Y dY' dY ▸ bY'
      rcases KP.ordinal_trichotomy_l K ((ord d Y dY).mem aY) ((ord d Y dY).mem bY) with eq|ab|ba
      · exact eq
      · exact (least a ab ha.1).elim
      · exact (ha.2 b ba h).elim
    · exact ⟨z,bounds.zeroBound,.inr ⟨ex,rfl⟩,fun b h =>
        (h.resolve_left (fun hb => ex ⟨b,hb.1⟩)).2.symm⟩
  refine ⟨g,fn0_of_function_l K gf,?_,fun d a da => ((read d a).mp da).2⟩
  intro d dd
  obtain ⟨a,_,da⟩ := gf.2.2 d dd
  rcases ((read d a).mp da).2 with ⟨⟨Y,dY,ay,_⟩,_⟩|⟨_,eq⟩
  · exact ⟨Y,a,dY,da,ay⟩
  · subst a
    obtain ⟨Y,_,dY⟩ := bounds.functions.2.1 d dd
    exact ⟨Y,z,dY,da,bounds.containsZero d Y dY⟩

include Z in
theorem gh_var_witness_on_large {D U W V κ z T A : M.Domain}
    (base : FilterZF.Base_d (ℳ:=M) D U) (bounds : GhVarAddressBound (M:=M) D W V κ z)
    (ord : ∀ d Y, Rd_entry_d d Y V → M.IsOrdinal Y)
    (au : M.mem A U) (hit : ∀ d, M.mem d A → ∃ a, GhVarWitness (M:=M) V T d a) :
    ∃ g, Fn0_d D κ g ∧ GhVarAddressEvery (M:=M) D V g ∧
      ∀ d, M.mem d A → ∃ a, Rd_entry_d d a g ∧ GhVarWitnessLeast (M:=M) V T d a := by
  obtain ⟨g,gf,valid,read⟩ := gh_var_witness_selector Z bounds ord
  refine ⟨g,gf,valid,fun d da => ?_⟩
  obtain ⟨a,_,dg⟩ := gf.2.1 d (base.bounds A au d da)
  exact ⟨a,dg,(read d a dg).resolve_right (fun h => h.1 (hit d da))⟩

set_predicate GhVarLocalExists / ghVarLocalExists_m (V L k f d) in M :=
  ⟪∃ Y x y, rd_entry0_sat_l(d,Y,V) ∧ y ∈ Y ∧ rd_entry0_sat_l(d,x,f) ∧ GhSliceLocalRel(L,d,k,x,y)⟫

/-- One internal bounded existential, with an actual representative of
the witness. This only uses the indicated atomic row and can be
iterated on further explicitly assembled local witness tables. -/
theorem gh_var_atomic_exists_iff {D U W V κ z L k H δ q G f a : M.Domain}
    (base : FilterZF.Base_d (ℳ:=M) D U)
    (bounds : GhVarAddressBound (M:=M) D W V κ z)
    (ord : ∀ d Y, Rd_entry_d d Y V → M.IsOrdinal Y)
    (qdata : GhVarOrdinalAddress Z D U κ H δ q)
    (reps : ∀ g, M.mem g H → Fn0_d D κ g ∧ GhVarAddressLarge (M:=M) U V g)
    (admit : ∀ g, Fn0_d D κ g → GhVarAddressEvery (M:=M) D V g → M.mem g H)
    (atom : ∀ f g a b, Rd_entry_d f a q → Rd_entry_d g b q →
      (GhSliceGlobalRel (M:=M) G k a b ↔ GhVarAtomLarge (M:=M) U L k f g))
    (fa : Rd_entry_d f a q) :
    (∃ b, M.mem b δ ∧ GhSliceGlobalRel (M:=M) G k a b) ↔
      ∃ A, M.mem A U ∧ ∀ d, M.mem d A → GhVarLocalExists (M:=M) V L k f d := by
  constructor
  · rintro ⟨b,bd,h⟩
    obtain ⟨g,gh,gb⟩ := qdata.onto b bd
    obtain ⟨A,au,ar⟩ := (atom f g a b fa gb).mp h
    obtain ⟨B,bu,br⟩ := (reps g gh).2
    obtain ⟨C,cu,ca,cb⟩ := base.meet A B au bu
    refine ⟨C,cu,fun d dc => ?_⟩
    obtain ⟨x,y,dx,dy,xy⟩ := ar d (ca d dc)
    obtain ⟨Y,y',dY,dy',yy⟩ := br d (cb d dc)
    have eq : y' = y := (fn0_function_l K (reps g gh).1).1.2 d y' y dy' dy
    subst y'
    exact ⟨Y,x,y,dY,yy,dx,xy⟩
  · rintro ⟨A,au,hit⟩
    obtainₛ C,un := ⟪D ∪ κ⟫
    obtainₛ T,_rel,read := ⟪d,y ∈ C | ∃ x, rd_entry0_sat_l(d,x,f) ∧ GhSliceLocalRel(L,d,k,x,y)⟫ using J
    have ex d (da : M.mem d A) : ∃ y, GhVarWitness (M:=M) V T d y := by
      obtain ⟨Y,x,y,dY,yy,dx,loc⟩ := hit d da
      exact ⟨y,Y,dY,yy,(read d y).mpr
        ⟨(un d).mpr (.inl (base.bounds A au d da)),(un y).mpr (.inr (bounds.bound d Y dY y yy)),x,dx,loc⟩⟩
    obtain ⟨g,gf,all,wit⟩ := gh_var_witness_on_large Z base bounds ord au ex
    obtain ⟨b,bd,gb⟩ := qdata.function.2.2 g (admit g gf all)
    refine ⟨b,bd,(atom f g a b fa gb).mpr ⟨A,au,fun d da => ?_⟩⟩
    obtain ⟨y,dy,⟨⟨Y,dY,yy,dt⟩,_⟩⟩ := wit d da
    obtain ⟨_,_,x,dx,loc⟩ := (read d y).mp dt
    exact ⟨x,y,dx,dy,loc⟩

#print axioms gh_var_witness_selector
#print axioms gh_var_witness_on_large
#print axioms gh_var_atomic_exists_iff
end UltimateL.Intro.RankMarker
