import UltimateL_WoodinSteelSharpCriticalRank
import YesMetaZFC.Model.SetTheory.Reflection.ZfcTransfer
/-! ZF (not ZFC) of the actual native critical-rank segment. The
bounded rank axiom and schema checks below adapt the corresponding proofs
in pinned YesMetaZFC, Reflection/ZfcTransfer (Apache-2.0): the choice
axiom is deleted and collection is instead derived from the actual
self-embedding and its pointwise fixed native rank-initial segment. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}}
private def nativeBase : Formula 1 0 :=
  .conj Axioms.extensionality.formula (.conj Axioms.emptySet.formula
    (.conj Axioms.pairing.formula (.conj Axioms.union.formula (.conj Axioms.powerSet.formula
      (.conj Axioms.infinity.formula Axioms.foundation.formula)))))
variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
private theorem native_base {ω δ X} (hω : M.IsOmega ω) (hδ : M.IsLimitOrdinal δ)
    (above : M.mem ω δ) (rank : V_d I δ X) (nx : Nonempty {x // M.mem x X})
    (ρ : Env (rt_model_l X nx) 0) : Formula.satisfies ρ nativeBase := by
  have tr := v_transitive_l I rank
  have ext := rt_model_ext_l hZF.1 tr nx
  have un (a) (ha : M.mem a X) : ∃ p, M.mem p X ∧ M.IsUnionOf p a := by
    obtain ⟨β,Y,hβ,hY,hAY⟩ := (ZF.v_unfold_l I hZF rank a).mp ha
    obtainₛ p,hp := ⟪⋃a⟫
    exact ⟨p,v_subset_mem_l I rank (ZF.v_mem_l I hZF hY rank hβ) (fun t ht =>
      ((hp t).mp ht).elim fun b hb => v_transitive_l I hY b (hAY b hb.1) t hb.2),hp⟩
  have same (x y : (rt_model_l X nx).Domain) : (rt_model_l X nx).SameMembers x y ↔ x.val = y.val :=
    ⟨fun h => congrArg Subtype.val (ext.eq_of_same_members x y h), fun h => (Subtype.ext h : x = y) ▸ fun _ => Iff.rfl⟩
  simp only [nativeBase, Formula.satisfies_conj_iff]
  refine_pack ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Axioms.extensionality, Sentence.ofFormula, Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_extensionalEq_iff_eq ext]
    exact ext.eq_of_same_members
  · obtain_dep ⟨e, he, heω⟩ := hω.1.1
    exact (Axioms.satisfies_emptySet_iff ρ.free).mpr
      ⟨⟨e, tr ω (ZF.v_ordinal_mem_l I hZF rank above) e heω⟩, fun z => he z.val⟩
  · apply (Axioms.satisfies_pairing_iff ρ.free).mpr
    intro a b
    obtain_dep ⟨p, hp, pair⟩ := (sc_v_pair_l (ZF.modelsKP hZF) hδ rank) a.val b.val a.property b.property
    exact ⟨⟨p, hp⟩, fun z => (pair z.val).trans (or_congr (same z a).symm (same z b).symm)⟩
  · apply (Axioms.satisfies_union_iff ρ.free).mpr
    intro A
    obtain_dep ⟨U, hu, un⟩ := un A.val A.property
    exact ⟨⟨U, hu⟩, fun z => (un z.val).trans
      ⟨fun ⟨a, ha, hz⟩ => ⟨⟨a, tr A.val A.property a ha⟩, ha, hz⟩, fun ⟨a, ha, hz⟩ => ⟨a.val, ha, hz⟩⟩⟩
  · apply (Axioms.satisfies_powerSet_iff ρ.free).mpr
    intro A
    obtainₛ P, power := ⟪𝒫(A.val)⟫
    exact ⟨⟨P, v_power_mem_l I rank hδ A.property power⟩, fun z => (power z.val).trans
      ⟨fun sub y hy => sub y.val hy, fun sub y hy => sub ⟨y, tr z.val z.property y hy⟩ hy⟩⟩
  · apply (Axioms.satisfies_infinity_iff ρ.free).mpr
    have hwX := ZF.v_ordinal_mem_l I hZF rank above
    refine ⟨⟨ω, hwX⟩, ?_, fun a ha => ?_⟩
    · obtain_dep ⟨e, he, heω⟩ := hω.1.1
      exact ⟨⟨e, tr ω hwX e heω⟩, fun z => he z.val, heω⟩
    · obtain_dep ⟨s, hs, hsω⟩ := hω.1.2 a.val ha
      exact ⟨⟨s, tr ω hwX s hsω⟩, fun z => (hs z.val).trans (or_congr_right
        ⟨fun h v => h v.val, fun h => (same z a).mp h ▸ fun _ => Iff.rfl⟩), hsω⟩
  · apply (Axioms.foundation_sat_iff_d ρ.free).mpr
    intro A hn
    obtain_dep ⟨z, hz⟩ := hn
    obtain_dep ⟨a, ha, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP hZF) ⟨z.val, hz⟩
    exact ⟨⟨a, tr A.val A.property a ha⟩, ha, fun y hy => minimal y.val hy⟩
private theorem sc_bound_graph (hKP : M.Models KP) {n} (φ : Delta0BinarySchema n)
    (ρ : Env M n) (X Y : M.Domain) : ∃ R, ∀ x y,
      Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y Y ∧ φ.toBinarySchema.denote ρ x y := by
  obtainₛ P, product := ⟪X ×ₖ Y⟫
  let η := (ρ.push X).push Y
  let ψ : Delta0UnarySchema (n + 2) := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] Formula.existsMem (.bound 2) (Formula.existsMem (.bound 2) (.conj
      (kpair0_m (.bound 2) (.bound 1) .newest)
      (binary_pred_m φ.toBinarySchema (fun i => .bound ⟨i.val + 5, by omega⟩) (.bound 1) .newest)))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (φ.delta0.bind_l _))) }
  have read p : ψ.toUnarySchema.denote η p ↔ ∃ x, M.mem x X ∧ ∃ y, M.mem y Y ∧
      KPair_d M p x y ∧ φ.toBinarySchema.denote ρ x y := by
    simp only [ψ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      kpair0_sat_l hKP.1, binary_pred_sat_l]
    rfl
  obtainₛ R, spec := ⟪p ∈ P | read(p)⟫ via₀ hKP
  refine ⟨R, fun x y => ⟨?_, ?_⟩⟩
  · rintro ⟨p, code, hp⟩
    obtain_dep ⟨a, ha, b, hb, pair, valid⟩ := ((spec p).mp hp).2
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M code pair
    exact ⟨ha, hb, valid⟩
  · rintro ⟨hx, hy, valid⟩
    obtain_dep ⟨p, code⟩ := (kp_pair_l hKP).total x y
    exact ⟨p, code, (spec p).mpr ⟨(product p).mpr ⟨x, hx, y, hy, code⟩,
      ⟨x, hx, y, hy, code, valid⟩⟩⟩

theorem bounded_rank_models_zf {w κ X : M.Domain}
    (hw : M.IsOmega w) (limit : M.IsLimitOrdinal κ) (wk : M.mem w κ) (rank : V_d I κ X)
    (bound : Sc_bound_d X) (nx : Nonempty {x // M.mem x X}) : (rt_model_l X nx).Models ZF := by
  let hKP := ZF.modelsKP hZF
  have trans := v_transitive_l I rank
  have closed := fun D (hD : M.mem D X) A (sub : M.MemberSubset A D) => v_subset_mem_l I rank hD sub
  have base := native_base hZF hw limit wk rank nx
  let N := rt_model_l X nx
  have collect {p} (φ : BinarySchema p) (ρ : Env N p) (D : N.Domain)
      (total : ∀ x, N.mem x D → ∃ y, φ.denote ρ x y) :
      ∃ B : N.Domain, ∀ x, N.mem x D → ∃ y, N.mem y B ∧ φ.denote ρ x y := by
    let η : Env M (p+1) := (image_env_l (M := N) (N := M) Subtype.val ρ).push X
    let ψ : Delta0BinarySchema (p+1) := {
      code := closedₛ[lr_rel_closed_l φ.code.erase φ.code.closed _ _ rfl
        (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))] lr_rel_m φ.code.erase (.bound 2)
        (Fin.cases .newest (Fin.cases (.bound 1) (fun i => .bound i.succ.succ.succ)))
      delta0 := deltaₛ lr_rel_delta_l .. }
    have read (x y : N.Domain) : ψ.toBinarySchema.denote η x.val y.val ↔ φ.denote ρ x y := by
      apply (BinarySchema.read_open _ _ η x.val y.val).trans
      exact (sc_relative_sat_l trans nx φ.code.erase φ.code.closed ((ρ.push x).push y) ((η.push x.val).push y.val)
        (.bound 2) _ rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))).trans (BinarySchema.denote_iff φ ρ x y).symm
    obtain_dep ⟨R, graph⟩ := sc_bound_graph hKP ψ η D.val X
    obtain_dep ⟨B, hb, witnesses⟩ := bound D.val R D.property (fun x hx => by
      let a : N.Domain := ⟨x, trans D.val D.property x hx⟩
      obtain_dep ⟨b, valid⟩ := total a hx
      exact ⟨b.val, b.property, (graph x b.val).mpr ⟨hx, b.property, (read a b).mpr valid⟩⟩)
    refine ⟨⟨B, hb⟩, fun x hx => ?_⟩
    obtain_dep ⟨y, hy, pair⟩ := witnesses x.val hx
    let b : N.Domain := ⟨y, trans B hb y hy⟩
    exact ⟨b, hy, (read x b).mp ((graph x.val y).mp pair).2.2⟩
  have separate {p} (φ : UnarySchema p) (ρ : Env N p) (D : N.Domain) :
      ∃ A : N.Domain, ∀ x, N.mem x A ↔ N.mem x D ∧ φ.denote ρ x := by
    let η : Env M (p+1) := (image_env_l (M := N) (N := M) Subtype.val ρ).push X
    let ψ : Delta0UnarySchema (p+1) := {
      code := closedₛ[lr_rel_closed_l φ.code.erase φ.code.closed _ _ rfl (Fin.cases rfl (fun _ => rfl))] lr_rel_m φ.code.erase (.bound 1) (Fin.cases .newest (fun i => .bound i.succ.succ))
      delta0 := deltaₛ lr_rel_delta_l .. }
    have read (x : N.Domain) : ψ.toUnarySchema.denote η x.val ↔ φ.denote ρ x := by
      apply (UnarySchema.read_open _ _ η x.val).trans
      exact (sc_relative_sat_l trans nx φ.code.erase φ.code.closed (ρ.push x) (η.push x.val)
        (.bound 1) _ rfl (Fin.cases rfl (fun _ => rfl))).trans (UnarySchema.denote_iff φ ρ x).symm
    obtain_dep ⟨A, spec⟩ := KP.separation_exists_d hKP ψ η D.val
    have ha := closed D.val D.property A (fun x hx => ((spec x).mp hx).1)
    exact ⟨⟨A, ha⟩, fun x => (spec x.val).trans (and_congr_right fun _ => read x)⟩
  refine ⟨rt_model_ext_l hKP.1 trans nx, fun s hs => ?_⟩
  rw [Structure.satisfiesSentence_iff]
  intro f
  have hb := base ⟨Fin.elim0, f⟩
  simp only [nativeBase, Formula.satisfies_conj_iff] at hb
  cases hs with
  | extensionality => exact hb.1
  | emptySet => exact hb.2.1
  | pairing => exact hb.2.2.1
  | union => exact hb.2.2.2.1
  | powerSet => exact hb.2.2.2.2.1
  | infinity => exact hb.2.2.2.2.2.1
  | foundation => exact hb.2.2.2.2.2.2
  | separation φ =>
      apply (Formula.satisfies_forallClosure_iff f (Axioms.Schema.separationCore φ)).mpr
      intro b
      balance [Iff.mpr, Axioms.Schema.separation_sat_iff_d, separate]
  | collection φ =>
      apply (Formula.satisfies_forallClosure_iff f (Axioms.Schema.collectionCore φ)).mpr
      intro b
      balance [Iff.mpr, Axioms.Schema.collection_sat_iff_d, collect]


#print axioms bounded_rank_models_zf
end UltimateL.Intro.RankMarker.SteelCaseTwo
