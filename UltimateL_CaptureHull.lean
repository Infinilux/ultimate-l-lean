import UltimateL_CaptureEval
import YesMetaZFC.SetTheory.Stationary.CountableCaptureHull

/-!
# Poveda Claims 2.6.1 and 2.8.2: internal hulls with a prescribed trace

`SkolemGraph` asks for a countable internally coded menu of operations and
the witness-selection property for the language in PrelimElem. `BoundedGraphs`
is the remaining rank/definability obligation for restricted Skolem terms.
Neither the existence of the large hull nor its exact trace is assumed.
The same proof treats projection (R = B) and capture (R = Vδ, B = Vδ+1).
-/

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
    {k : Kind} {ω δ A B X Y J D T G L R S N b E : M.Domain}
    {r : M.Domain → M.Domain → Prop} {names smaller : List M.Domain}

/-- A Skolem choice is required only for tuples in the ambient algebra.
The operation graph acts on an internal label and an internal finite tuple.
The witness may depend on the tuple, but not on a proposed submodel. -/
structure SkolemGraph (I : 𝒞.Interpretation M) (ω A D T G : M.Domain)
    (r : M.Domain → M.Domain → Prop) : Prop where
  fn : M.IsSetFunctionFromTo I G D A
  count : M.CardinalLessOrEqual I T ω
  witness : ∀ {n : Nat} (φ : Form (n+1)) (a : Fin n → M.Domain),
    (∀ i, M.mem (a i) A) →
    (∃ x, M.mem x A ∧ Sat M r A φ (push x a)) →
    ∃ x, Sat M r A φ (push x a) ∧ ∀ H, (∀ i, M.mem (a i) H) → Fc_value_d I ω T G H x

theorem SkolemGraph.elementary (sk : SkolemGraph I ω A D T G r)
    (sub : Sub M J A) (closed : Fc_closed_d I ω T G J) : Elem M r A J := by
  apply (tarskiVaught M r A J sub).mpr
  intro n φ a ha hx
  obtain ⟨x, sat, choose⟩ := sk.witness φ a (fun i => sub _ (ha i)) hx
  exact ⟨x, closed x (choose J ha), sat⟩

theorem small_pair_union (Z : M.Models ZF) (hw : M.IsOmega ω)
    (above : M.mem ω δ) (card : M.IsCardinal I δ)
    (xs : Small I k ω δ X) (ys : Small I k ω δ Y)
    (un : M.IsUnionOfTwo S X Y) : Small I k ω δ S := by
  cases k with
  | countable => exact ZF.countable_union_two_l I Z hw xs ys un
  | full =>
    obtain ⟨a, ha, sx⟩ := xs.has_bound Z card.1 above
    obtain ⟨b, hb, sy⟩ := ys.has_bound Z card.1 above
    obtain ⟨μ, hm, _, sm⟩ := Fc_below_d.union_l I Z hw card.1 above
      (fc_below_l I Z card.1 above ha sx) (fc_below_l I Z card.1 above hb sy) un
    exact strict_of_bound Z card hm sm

theorem SkolemGraph.small_hull (sk : SkolemGraph I ω A D T G r)
    (C : M.Models ZFC) (hw : M.IsOmega ω) (above : M.mem ω δ) (card : M.IsCardinal I δ)
    (ss : Small I k ω δ S) (hull : Fc_hull_d I ω A T G S J) :
    Small I k ω δ J := by
  let Z := ZFC.models_zf_l C
  cases k with
  | countable =>
    have inf : M.IsInfiniteCardinal I ω ω :=
      ⟨ZF.omega_cardinal_l I Z hw, ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
    exact ZFC.fc_hull_bound_l I C hw inf sk.fn sk.count ss hull
  | full =>
    obtain ⟨a, ha, sa⟩ := ss.has_bound Z card.1 above
    obtain ⟨μ, hm, inf, sm⟩ := fc_below_l I Z card.1 above ha sa
    obtain ⟨f, hf⟩ := sk.count
    obtain ⟨g, hg⟩ := inf.2
    have tm := ZF.exists_compositionInjection Z I hf hg
    exact strict_of_bound Z card hm (ZFC.fc_hull_bound_l I C hw inf sk.fn tm sm hull)

/-- Build the actual set H = Hull(X ∪ Y) by the internal ω-chain and
derive all clauses of the side condition, including the size bound. -/
theorem SkolemGraph.seed (sk : SkolemGraph I ω A D T G r)
    (C : M.Models ZFC) (hw : M.IsOmega ω) (above : M.mem ω δ) (card : M.IsCardinal I δ)
    (hx : XCond I k ω δ r A names X) (sy : Small I k ω δ Y) (ya : Sub M Y A) :
    ∃ H, Fc_seed_d I ω A T G X Y H ∧ XCond I k ω δ r A names H := by
  let Z := ZFC.models_zf_l C
  obtain ⟨U, un⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) X Y
  have ua : M.MemberSubset U A := fun x h => ((un x).mp h).elim (hx.1.1 x) (ya x)
  have us := small_pair_union Z hw above card hx.2.2 sy un
  obtain ⟨_, _, H, _, _, _, _, _, hull⟩ :=
    ZF.fc_hull_chain_l I Z hw (T := T) sk.fn ua
  have xh : Sub M X H := fun x h => hull.1 x ((un x).mpr (Or.inl h))
  have yh : Sub M Y H := fun x h => hull.1 x ((un x).mpr (Or.inr h))
  refine ⟨H, ⟨xh, yh, hull.2.1, hull.2.2.1, ?_⟩,
    sk.elementary hull.2.1 hull.2.2.1, fun x h => xh x (hx.2.1 x h),
    sk.small_hull C hw above card us hull⟩
  intro B xb yb c
  exact hull.2.2.2 B (fun x h => ((un x).mp h).elim (xb x) (yb x)) c

/-- A restricted term taking a low value has a function graph definable
over the old parameters. Its pairs lie in a common window W ∈ B. No
membership of the graph in the old model or in the new model is assumed.
This remains a separate obligation for each concrete Skolemization. -/
def BoundedGraphs (I : 𝒞.Interpretation M) (ω A X R B T G : M.Domain)
    (r : M.Domain → M.Domain → Prop) : Prop :=
  ∀ n s P L z, M.mem n ω → M.IsSetFunctionFromTo I s n R → M.IsRangeOf I P s →
    Fc_seed_d I ω A T G X P L → M.mem z L → M.mem z R →
    ∃ g W, definableIn M r A X g ∧ M.mem W B ∧ Sub M g W ∧
      M.IsSetFunction I g ∧ M.PairMember I s z g

theorem rank_downward (Z : M.Models ZF) (rank : V_d I b B)
    (h : M.mem X B) (sub : Sub M Y X) : M.mem Y B := by
  obtain ⟨i, W, hi, vw, xw⟩ := (ZF.v_unfold_l I Z rank X).mp h
  exact (ZF.v_unfold_l I Z rank Y).mpr ⟨i, W, hi, vw, fun y hy => xw y (sub y hy)⟩

section Kuratowski
variable (C : M.Models ZFC)
local notation "I₀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

/-- Exact trace with different windows for the values and their graphs.
A finite tuple is extracted from the actual least hull by `fc_seed_finite_l`,
rather than assuming all elements already occur in a one-step closure. -/
theorem seed_exact {r' : M.Domain → M.Domain → Prop} (hw : M.IsOmega ω) (std : Omega_std_d ω) (rank : V_d I₀ b B)
    (sk : SkolemGraph I₀ ω A D T G r) (ex : Elem M r A X) (en : Elem M r' B N)
    (contain : ∀ v, M.mem v X → M.mem v B → M.mem v N)
    (seed : Trace M N R S) (h : Fc_seed_d I₀ ω A T G X S J)
    (code : BoundedGraphs I₀ ω A X R B T G r) :
    Trace M J R S := by
  let Z := ZFC.models_zf_l C
  intro z
  constructor
  · exact fun hz => ⟨h.2.1 z hz, seed.right z hz⟩
  · rintro ⟨hz, zr⟩
    obtain ⟨L, ⟨n, s, P, hn, fs, ran, l⟩, zl⟩ :=
      (ZF.fc_seed_finite_l I₀ Z hw sk.fn h z).mp hz
    obtain ⟨g, W, dg, wb, gw, fg, edge⟩ := code n s P L z hn
      (fs.mono_target_l I₀ seed.right) ran l zl zr
    have gb := rank_downward Z rank wb gw
    have zn := restricted_value_mem (ZF.modelsKP Z) ex en (v_transitive_l I₀ rank)
      contain std hn (fs.mono_target_l I₀ seed.left) dg gb fg edge
    exact (seed z).mpr ⟨zn, zr⟩

/-- The projection's lifting clause, including the old rank cutoff. -/
theorem projection_lift (hw : M.IsOmega ω) (std : Omega_std_d ω)
    (above : M.mem ω δ) (card : M.IsCardinal I₀ δ)
    (rank : V_d I₀ b B) (db : M.mem δ b) (ba : Sub M B A)
    (sk : SkolemGraph I₀ ω A D T G r)
    (hx : XCond I₀ k ω δ r A names X)
    (hy : XCond I₀ k ω δ r B smaller Y)
    (tr : Trace M X B J) (ey : EndExt M δ (V_d I₀) Y J)
    (code : BoundedGraphs I₀ ω A X B B T G r) :
    ∃ H, XCond I₀ k ω δ r A names H ∧ EndExt M δ (V_d I₀) H X ∧ Trace M H B Y := by
  let Z := ZFC.models_zf_l C
  obtain ⟨H, hull, hH⟩ := sk.seed C hw above card hx hy.2.2 (hy.1.1.trans ba)
  have yy : Trace M Y B Y := fun x => ⟨fun h => ⟨h, hy.1.1 x h⟩, And.left⟩
  have eq := seed_exact C hw std rank sk hx.1 hy.1
    (fun v xv vb => ey.1 v ((tr v).mpr ⟨xv, vb⟩)) yy hull code
  have δB : Sub M δ B := fun x hx' => ZF.v_ordinal_mem_l I₀ Z rank
    ((v_ordinal_l I₀ rank).transitive _ db _ hx')
  refine ⟨H, hH, ey.of_restrict tr eq hull.1 δB ?_, eq⟩
  rintro x ⟨β, _, hd, U, vu, hx'⟩
  exact v_transitive_l I₀ rank _ (ZF.v_mem_l I₀ Z vu rank
    ((v_ordinal_l I₀ rank).transitive _ db _ hd)) x hx'

/-- The complete exact-projection property, conditional only on the listed
model, Skolem and restricted-graph hypotheses. The map is total even
outside the poset; the order and lifting clauses apply on its carrier. -/
theorem lemma_2_6 (hw : M.IsOmega ω) (std : Omega_std_d ω)
    (above : M.mem ω δ) (card : M.IsCardinal I₀ δ)
    (rank : V_d I₀ b B) (db : M.mem δ b) (ba : Sub M B A)
    (namedB : B ∈ names) (named : ∀ x, x ∈ smaller → x ∈ names)
    (inside : ∀ x, x ∈ smaller → M.mem x B)
    (sk : SkolemGraph I₀ ω A D T G r)
    (code : ∀ X, XCond I₀ k ω δ r A names X → BoundedGraphs I₀ ω A X B B T G r) :
    ∃ π : M.Domain → M.Domain,
      (∀ X, Trace M X B (π X)) ∧
      (∀ X, XCond I₀ k ω δ r A names X → XCond I₀ k ω δ r B smaller (π X)) ∧
      (∀ X Y, EndExt M δ (V_d I₀) Y X → EndExt M δ (V_d I₀) (π Y) (π X)) ∧
      (∀ X Y, XCond I₀ k ω δ r A names X → XCond I₀ k ω δ r B smaller Y →
        EndExt M δ (V_d I₀) Y (π X) →
        ∃ H, XCond I₀ k ω δ r A names H ∧ EndExt M δ (V_d I₀) H X ∧ π H = Y) := by
  let Z := ZFC.models_zf_l C
  obtain ⟨π, tr⟩ := Classical.axiomOfChoice
    (fun X => KP.intersection_exists_d (ZF.modelsKP Z) X B)
  refine ⟨π, tr, fun X h => h.project Z ba (h.2.1 B namedB) named inside (tr X),
    fun X Y h => h.restrict (tr X) (tr Y), ?_⟩
  intro X Y hx hy ey
  obtain ⟨H, hh, eh, th⟩ :=
    projection_lift C hw std above card rank db ba sk hx hy (tr X) ey (code X hx)
  exact ⟨H, hh, eh, Trace.unique (tr H) th Z.1⟩

end Kuratowski
end UltimateL.CaptureModel
