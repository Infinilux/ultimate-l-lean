import UltimateL_WoodinGHWoodinProductLos

/-! # Point witnesses for the actual HOD product

The point sets G_x^σ need not belong to HOD[pσ]. They are recorded by an
*ambient* object-model relation T(σ,b), e.g. absolute code evaluation at x.
A witness chosen with that extra requirement is still a local HOD object.
The assignment is internal even though its test was not available inside
the individual HODs. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {I U P F : M.Domain}

noncomputable def point (u : IsFilter_d (ℳ:=M) I U) (T : M.Domain) (x : Germ u F) : Prop :=
  Quotient.liftOn x (fun f => Large I U fun i => Rd_entry_d i.val (val f i) T) (fun f g eq => propext (by
    change Large I U (fun i => val f i = val g i) at eq
    exact ⟨fun h => large_mono (large_and u h eq) (fun _ a => a.2 ▸ a.1),
      fun h => large_mono (large_and u h eq) (fun _ a => a.2.symm ▸ a.1)⟩))

theorem point_read (u : IsFilter_d (ℳ:=M) I U) (T : M.Domain) (f : Section I F) :
    point u T (germ u f) ↔ Large I U fun i => Rd_entry_d i.val (val f i) T := Iff.rfl

include Z in
/-- Implement arbitrary ambient, definable witness tests on a large set.
The test may involve an exterior real or filter table. -/
theorem choose_external (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U)
    {k} (ψ : BinarySchema k) (η : Env M k)
    (yes : Large I U fun i => ∃ x, ψ.denote η i.val x)
    (internal : ∀ (i : Index I) x, ψ.denote η i.val x → Hb_d (param params i) x) :
    ∃ f : Section I F, Large I U fun i => ψ.denote η i.val (val f i) := by
  obtain ⟨A,au,hit⟩ := yes
  obtain ⟨Y,collect⟩ := ZF.collection_exists_d Z ψ η A (fun i h => hit ⟨i,u.1.1 A au i h⟩ h)
  obtainₛ W,cup := ⟪I ∪ Y⟫
  obtain ⟨R,_,rows⟩ := ZF.exists_setRelationOn_of_denote Z J ψ η W
  obtainₛ w,empty := ⟪∅[M]⟫
  let χ : BinarySchema 3 := ⟨closedₛ defaultWitness_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let ξ : Env M 3 := ⟨fun j => [A,R,w].get j,fun _ => w⟩
  have law i x : χ.denote ξ i x ↔ DefaultWitness (M:=M) A R w i x := by
    simp only [χ,schema_eval,defaultWitness_sat_l Z]
    rfl
  obtain ⟨C,s,fs,sel⟩ := varying_hod_schema Z params χ ξ (fun i ii => by
    by_cases ia : M.mem i A
    · obtain ⟨x,xy,h⟩ := collect i ia
      exact ⟨x,(law i x).mpr (.inl ⟨ia,(rows i x).mpr ⟨(cup i).mpr (.inl ii),(cup x).mpr (.inr xy),h⟩⟩)⟩
    · exact ⟨w,(law i w).mpr (.inr ⟨ia,rfl⟩)⟩) (fun i hi p ip x v => by
      rcases (law i x).mp v with ⟨_,ix⟩ | ⟨_,rfl⟩
      · let j : Index I := ⟨i,hi⟩
        have eq := (fn0_function_l K params).1.2 i _ _ (param_entry params j) ip
        exact eq ▸ internal j x ((rows i x).mp ix).2.2
      · exact ha_ordinal_l Z false p (Structure.IsOrdinal.of_no_members empty))
  let f : Section I F := ⟨C,s,fs,fun i p x ip ix => (sel i x ix).2 p ip⟩
  refine ⟨f,A,au,fun i ia => ?_⟩
  have ix := ((law i.val _).mp (sel i.val _ (val_entry f i)).1).resolve_right (fun h => h.1 ia)
  exact ((rows i.val _).mp ix.2).2.2

/-- Unlike ordinary Łoś for a pure formula, this witness is required to
belong to all the point filters on one measure-one set. These filters are
not assumed to be elements of any of the local HODs. -/
theorem point_exists (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U) (T : M.Domain)
    {n} (φ : Formula 1 (n+1)) (hc : φ.FreeClosed) (a : Fin n → Section I F) (o : Section I F) :
    (Large I U fun i => ∃ x : (hb_model_l Z (param params i)).Domain,
      Rd_entry_d i.val x.val T ∧ Formula.satisfies ((localEnv Z params i a o).push x) φ) ↔
      ∃ x : (model Z u.1 F).Domain, point u.1 T x ∧
        Formula.satisfies ((productEnv Z u.1 a o).push x) φ := by
  obtain ⟨ψ,η,matrix⟩ := witness_schema Z φ hc params a o
  let e : Fin (n+1+2) → Fin (n+1+1+2) := Fin.cases 0 (Fin.cases 1 (fun j => j.succ.succ.succ))
  let χ : BinarySchema (n+1+1) := ⟨Definitional.ClosedFormula.of_open
    (.conj (rd_entry0_m (.bound 1) .newest (.bound 2)) (ψ.code.erase.rename e))
    (by exact ⟨rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,by simp⟩)⟩
  have law i x : χ.denote (η.push T) i x ↔ Rd_entry_d i x T ∧ ψ.denote η i x := by
    have eq : ((((η.push T).push i).push x).reindex e) = (η.push i).push x := by
      rw [Env.mk.injEq]
      exact ⟨funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))),rfl⟩
    simp only [χ,schema_eval,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1,Formula.satisfies_rename,eq]
    rfl
  have inside i x (hx : χ.denote (η.push T) i.val x) : Hb_d (param params i) x := by
    obtain ⟨h,_⟩ := (matrix i x).mp ((law _ _).mp hx).2
    exact h
  have lift (f : Section I F) :
      Formula.satisfies ((productEnv Z u.1 a o).push (germ u.1 f)) φ ↔
        Large I U (fun i => Formula.satisfies ((localEnv Z params i a o).push (atRow Z params i f)) φ) := by
    have po : (productEnv Z u.1 a o).push (germ u.1 f) = productEnv Z u.1 (Fin.cases f a) o := by
      rw [Env.mk.injEq]; exact ⟨funext (Fin.cases rfl (fun _ => rfl)),rfl⟩
    have row i : (localEnv Z params i a o).push (atRow Z params i f) = localEnv Z params i (Fin.cases f a) o := by
      rw [Env.mk.injEq]; exact ⟨funext (Fin.cases rfl (fun _ => rfl)),rfl⟩
    simp only [po,row,los Z params u φ hc]
  constructor
  · intro h
    obtain ⟨f,ff⟩ := choose_external Z params u χ (η.push T) (large_mono h (fun i hit => by
      obtain ⟨x,tag,sat⟩ := hit
      exact ⟨x.val,(law _ _).mpr ⟨tag,(matrix i x.val).mpr ⟨x.property,sat⟩⟩⟩)) inside
    refine ⟨germ u.1 f,(point_read u.1 T f).mpr (large_mono ff (fun _ t => ((law _ _).mp t).1)),(lift f).mpr ?_⟩
    exact large_mono ff (fun i t => by
      obtain ⟨_,sat⟩ := (matrix i _).mp ((law _ _).mp t).2
      exact sat)
  · rintro ⟨x,hx,ok⟩
    revert hx ok
    refine Quotient.inductionOn x (fun f hx ok => ?_)
    exact large_mono (large_and u.1 ((point_read u.1 T f).mp hx) ((lift f).mp ok))
      (fun i h => ⟨atRow Z params i f,h⟩)

#print axioms choose_external
#print axioms point_exists
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
