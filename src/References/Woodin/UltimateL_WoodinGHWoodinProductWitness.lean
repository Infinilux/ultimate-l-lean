import UltimateL_WoodinGHWoodinProductTruth

/-! # Boolean and existential steps of Łoś for the actual HOD product
No external function on the coordinate set is promoted to a section.
A genuine witness relation on one measure-one set suffices; off it the
chosen internal graph is totalized by the empty set. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {I U F P : M.Domain}

theorem large_mono {p q : Index I → Prop} (x : Large I U p)
    (imp : ∀ i, p i → q i) : Large I U q :=
  let ⟨A,au,t⟩ := x
  ⟨A,au,fun i hi => imp i (t i hi)⟩

theorem large_and (u : IsFilter_d (ℳ:=M) I U) {p q : Index I → Prop}
    (x : Large I U p) (y : Large I U q) : Large I U (fun i => p i ∧ q i) := by
  obtain ⟨A,au,a⟩ := x
  obtain ⟨B,bu,b⟩ := y
  obtain ⟨C,cu,ca,cb⟩ := u.2.2.2 A B au bu
  exact ⟨C,cu,fun i h => ⟨a i (ca i.val h),b i (cb i.val h)⟩⟩

theorem large_inhabited (u : Maximal_d (ℳ:=M) I U) {p : Index I → Prop}
    (x : Large I U p) : ∃ i, p i := by
  obtain ⟨A,au,r⟩ := x
  obtain ⟨i,ia⟩ := u.2.1 A au
  exact ⟨⟨i,u.1.1 A au i ia⟩,r _ ia⟩

/-- The quotient filter decides the *exact* internally definable set of rows.
No appeal to decisiveness for arbitrary meta-level predicates. -/
theorem decides {n} (φ : Formula 1 n) (hc : φ.FreeClosed) (params : Fn0_d I P F)
    (u : Maximal_d (ℳ:=M) I U) (a : Fin n → Section I F) (o : Section I F) :
    Large I U (fun i => Formula.satisfies (localEnv Z params i a o) φ) ∨
      Large I U (fun i => ¬Formula.satisfies (localEnv Z params i a o) φ) := by
  obtain ⟨T,sub,read⟩ := internal_truth Z φ hc params a o
  obtainₛ B,br := ⟪i ∈ I | i ∉ T⟫
  obtainₛ P₀,pow := ⟪𝒫(I)⟫
  rcases maximal_decides_d K pow u sub br with yes | no
  · exact .inl ⟨T,yes,fun i h => (read i).mp h⟩
  · exact .inr ⟨B,no,fun i h t => ((br i.val).mp h).2 ((read i).mpr t)⟩

theorem large_constant (u : Maximal_d (ℳ:=M) I U) (x : Prop) :
    Large I U (fun _ => x) ↔ x :=
  ⟨fun h => (large_inhabited u h).elim fun _ q => q,fun h => ⟨I,u.1.2.1,fun _ _ => h⟩⟩

private theorem stable {p : Index I → Prop} (d : Large I U p ∨ Large I U (fun i => ¬p i)) :
    Large I U (fun i => p i ↔ Large I U p) := by
  by_cases h : Large I U p
  · exact large_mono h fun _ hi => iff_of_true hi h
  · exact large_mono (d.resolve_left h) fun _ no => iff_of_false no h

theorem boolean_step (u : Maximal_d (ℳ:=M) I U) {p q : Index I → Prop}
    (dp : Large I U p ∨ Large I U (fun i => ¬p i))
    (dq : Large I U q ∨ Large I U (fun i => ¬q i)) (b : Prop → Prop → Prop) :
    b (Large I U p) (Large I U q) ↔ Large I U (fun i => b (p i) (q i)) := by
  have s := large_and u.1 (stable dp) (stable dq)
  constructor
  · intro yes
    exact large_mono s (fun _ h => (propext h.1).symm ▸ (propext h.2).symm ▸ yes)
  · intro yes
    obtain ⟨i,h,k⟩ := large_inhabited u (large_and u.1 s yes)
    exact propext h.1 ▸ propext h.2 ▸ k

set_predicate DefaultWitness / defaultWitness_m (A T w i x) in M using Z.1 :=
  ⟪(i ∈ A ∧ rd_entry0_sat_l(i,x,T)) ∨ (i ∉ A ∧ Formula.satisfies_extensionalEq_iff_eq(x,w))⟫

/-- Lift an almost-everywhere existential statement over the varying actual
HODs, for an arbitrary formula with finitely many internally represented
parameters. Successful rows keep the very same witness relation. -/
theorem exists_step {n} (φ : Formula 1 (n+1)) (hc : φ.FreeClosed) (params : Fn0_d I P F)
    (u : Maximal_d (ℳ:=M) I U) (a : Fin n → Section I F) (o : Section I F) :
    (Large I U fun i => ∃ x : (hb_model_l Z (param params i)).Domain,
      Formula.satisfies ((localEnv Z params i a o).push x) φ) ↔
    ∃ f : Section I F, Large I U fun i =>
      Formula.satisfies ((localEnv Z params i a o).push (atRow Z params i f)) φ := by
  constructor
  · rintro ⟨A,au,good⟩
    obtain ⟨ψ,η,matrix⟩ := witness_schema Z φ hc params a o
    have ti i (h : M.mem i A) : ∃ x, ψ.denote η i x := by
      let j : Index I := ⟨i,u.1.1 A au i h⟩
      obtain ⟨x,sat⟩ := good j h
      exact ⟨x.val,(matrix j x.val).mpr ⟨x.property,sat⟩⟩
    obtain ⟨Y,collect⟩ := ZF.collection_exists_d Z ψ η A ti
    obtainₛ W,cup := ⟪I ∪ Y⟫
    obtain ⟨T,_,tests⟩ := ZF.exists_setRelationOn_of_denote Z J ψ η W
    obtainₛ w,empty := ⟪∅[M]⟫
    let χ : BinarySchema 3 := ⟨closedₛ defaultWitness_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
    let ξ : Env M 3 := ⟨fun j => [A,T,w].get j,fun _ => w⟩
    have law i x : χ.denote ξ i x ↔ DefaultWitness (M:=M) A T w i x := by
      simp only [χ,schema_eval,defaultWitness_sat_l Z]
      rfl
    obtain ⟨C,s,fs,sel⟩ := varying_hod_schema Z params χ ξ (fun i ii => by
      by_cases ia : M.mem i A
      · obtain ⟨x,xy,h⟩ := collect i ia
        exact ⟨x,(law i x).mpr (.inl ⟨ia,(tests i x).mpr ⟨(cup i).mpr (.inl ii),(cup x).mpr (.inr xy),h⟩⟩)⟩
      · exact ⟨w,(law i w).mpr (.inr ⟨ia,rfl⟩)⟩) (fun i hi p ip x v => by
        rcases (law i x).mp v with ⟨_,ix⟩ | ⟨_,rfl⟩
        · let j : Index I := ⟨i,hi⟩
          have eq := (fn0_function_l K params).1.2 i _ _ (param_entry params j) ip
          obtain ⟨hx,_⟩ := (matrix j x).mp ((tests i x).mp ix).2.2
          exact eq ▸ hx
        · exact ha_ordinal_l Z false p (Structure.IsOrdinal.of_no_members empty))
    let f : Section I F := ⟨C,s,fs,fun i p x ip ix => (sel i x ix).2 p ip⟩
    refine ⟨f,A,au,fun i ia => ?_⟩
    have ix := ((law i.val _).mp (sel i.val _ (val_entry f i)).1).resolve_right (fun h => h.1 ia)
    obtain ⟨_,yes⟩ := (matrix i _).mp ((tests i.val _).mp ix.2).2.2
    exact yes
  · rintro ⟨f,h⟩
    exact large_mono h fun i hi => ⟨atRow Z params i f,hi⟩

#print axioms decides
#print axioms exists_step
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
