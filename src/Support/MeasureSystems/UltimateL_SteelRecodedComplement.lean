import UltimateL_SteelForcingLift
import UltimateL_WellFoundedSealing
import YesMetaZFC.Model.Forcing.Ground.CheckPool

/-! Recoding both alphabets must preserve projections on new reals
in each forcing extension. Ground-model projection equality alone
does not suffice for the forcing clause of TreeBaire. -/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro

universe u v
section Images
variable {M : Structure.{u}} {N : Structure.{v}}
variable (Z : M.Models ZF) (ZN : N.Models ZF) (j : FullMap M N)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)
local_alias "i" => j.map

theorem CoordInj.image {w P H Q Y f e : M.Domain}
    (he : CoordInj Z w P H Q Y f e) :
    CoordInj ZN (i w) (i P) (i H) (i Q) (i Y) (i f) (i e) := by
  have inj := image_injection_l (hEN := ZN.1) (hPN := KP.exists_pair (ZF.modelsKP ZN))
    i j.inj j.full he.inj
  have edge (a b r : M.Domain) :
      M.PairMember I a b r ↔ N.PairMember J (i a) (i b) (i r) :=
    image_entry_iff_l i j.inj j.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1 a b r
  refine ⟨inj, ?_⟩
  intro p q
  constructor
  · intro pq
    obtain ⟨p', hp', rfl⟩ := (j.full Q _).mp (inj.1.input_mem_of_pairMember pq)
    obtain ⟨q', hq', rfl⟩ := (j.full Y _).mp (inj.1.output_mem_of_pairMember pq)
    obtain ⟨_, _, a, b, c, hp, hq, bc⟩ := (he.graph p' q').mp ((edge p' q' e).mpr pq)
    exact ⟨j.mem.mpr hp', j.mem.mpr hq', i a, i b, i c, image_kpair_l i j.full hp,
      image_kpair_l i j.full hq, (edge b c f).mp bc⟩
  · rintro ⟨hp, hq, a, b, c, hpa, hqa, bc⟩
    obtain ⟨p', hp', rfl⟩ := (j.full Q p).mp hp
    obtain ⟨q', hq', rfl⟩ := (j.full Y q).mp hq
    obtain ⟨a', b', hpa', rfl, rfl⟩ :=
      image_kpair_pull_l (ZF.modelsKP Z) ZN.1 i j.inj j.full hpa
    obtain ⟨a'', c', hqa', eq, rfl⟩ :=
      image_kpair_pull_l (ZF.modelsKP Z) ZN.1 i j.inj j.full hqa
    have h : a'' = a' := j.inj eq
    subst a''
    exact (edge p' q' e).mp ((he.graph p' q').mpr ⟨hp', hq', a', b', c',
      hpa', hqa', (edge b' c' f).mpr bc⟩)

theorem recode_projection_image {w P H Q Y f e F₀ F₁ T₀ T₁ : M.Domain}
    (hw : M.IsOmega w) (he : CoordInj Z w P H Q Y f e)
    (words₀ : Fseq_space_d I w Q F₀) (words₁ : Fseq_space_d I w Y F₁)
    (tree : Tree_d F₀ T₀)
    (nodes : ∀ r, M.mem r T₁ ↔ M.mem r F₁ ∧ ∃ s, M.mem s T₀ ∧ Fseq_recode_d I e s r)
    (x : N.Domain) :
    Tp_projection_d J (i w) (i w) (i Y) (i F₁) (i T₁) x ↔
      Tp_projection_d J (i w) (i w) (i Q) (i F₀) (i T₀) x := by
  have hω := image_omega_kp_l i j.inj j.full Z (ZF.modelsKP ZN) hw
  obtain ⟨T, _, nodes', proj⟩ := recode_tree_of_inj ZN hω (he.image Z ZN j)
    (image_fseq_l Z ZN i j.inj j.full hw hω words₀)
    (image_fseq_l Z ZN i j.inj j.full hw hω words₁)
    (image_tree_l i j.inj j.full tree)
  have lift {s r} (hs : M.mem s T₀) (rec : Fseq_recode_d I e s r) :
      Fseq_recode_d J (i e) (i s) (i r) := by
    obtain ⟨_, _, fn⟩ := (words₀ s).mp (tree.1 s hs)
    exact image_fseq_recode_l Z ZN i j.inj j.full he.inj.1 fn rec
  have eq : i T₁ = T := by
    apply ZN.1.eq_of_same_members
    intro r
    constructor
    · intro hr
      obtain ⟨s, hs, rfl⟩ := (j.full T₁ _).mp hr
      obtain ⟨sf, t, ht, rec⟩ := (nodes s).mp hs
      exact (nodes' _).mpr ⟨j.mem.mpr sf, i t, j.mem.mpr ht, lift ht rec⟩
    · intro hr
      obtain ⟨rf, t, ht, rec⟩ := (nodes' _).mp hr
      obtain ⟨s, hs, rfl⟩ := (j.full T₀ _).mp ht
      obtain ⟨n, _, sf⟩ := (words₀ s).mp (tree.1 s hs)
      obtain ⟨v, _, hv⟩ := ZF.fseq_compose_l I Z he.inj.1 sf
      have same : i v = r := Fseq_recode_d.unique_l J ZN.1 (lift hs hv) rec
      have vf : M.mem v F₁ := j.mem.mp (same.symm ▸ rf)
      exact same ▸ j.mem.mpr ((nodes v).mpr ⟨vf, s, hs, hv⟩)
  rw [eq]
  exact proj x
end Images

/-- On the given forcing, the recoded ground trees are forced to be
complementary whenever the ground representation has the required
completeness and the real-name budget is below that completeness. -/
theorem rq_ground_pair_forcing
    (CM : M.Models ZFC) (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    {B U w R A κ P U_t Q₀ F₀ T₀ S_B W_B μ : M.Domain}
    (O : Cond_order_d M B U B)
    (real : Baire_d (pairs CM) w R)
    (oκ : M.IsOrdinal κ) (wκ : M.mem w κ) (hμ : M.mem μ κ)
    (names : M.IsCartesianProduct (pairs CM) S_B w B)
    (power : M.IsPowerSetOf W_B S_B)
    (bound : M.CardinalLessOrEqual (pairs CM) W_B μ)
    (small : M.CardinalLessOrEqual (pairs CM) U_t w)
    (pool : Rq_complete_pool_d w P κ U_t)
    (gc : RQGroundComplement (ZFC.models_zf_l CM) w R A κ P U_t Q₀ F₀ T₀)
    (pair₀ : M.IsCartesianProduct (pairs CM) Q₀ w P)
    (words₀ : Fseq_space_d (pairs CM) w Q₀ F₀) (tree₀ : Tree_d F₀ T₀)
    (measured : ∀ x, Fn0_d w w x →
      (M.mem x A ↔ Td_measured_projection_d w P Q₀ T₀ U_t x)) :
    ∃ H Y F T S, M.IsOrdinal H ∧ GroundPair (ZFC.models_zf_l CM) w R A H Y F T S ∧
      QComplements (M := M) B U w Y F T S := by
  let Z := ZFC.models_zf_l CM
  obtain ⟨H, Y, F, _, _, _, _, T, S, oH, _, words, _, _, enc₀, enc₁, nodes₀, nodes₁, pair⟩ :=
    unify_ground_pair_exact CM real gc.oΛ pair₀ gc.pair words₀ gc.space tree₀ gc.tree₁ gc.proj₀ gc.proj₁
  refine ⟨H, Y, F, T, S, oH, pair, (qComplements_iff B U w Y F T S).mpr ?_⟩
  intro b hb _
  let args : Fin 5 → M.Domain := fun j => [w,Y,F,T,S].get j
  obtain ⟨τ, checked⟩ := Classical.axiomOfChoice (fun j : Fin 5 =>
    (zf_check_l M Z hb (args j)).imp fun _ h => h.1)
  refine ⟨τ, checked, forces_countable CM O count complement_m complement_m_freeClosed τ
    (fun j => check_name_l M (check_range_l M Z) hb (checked j)) hb ?_⟩
  intro G g gb ξ val
  let ZE := preserves_zf_l O Z g
  obtain ⟨e, check, full, inj⟩ := check_map_l O Z g gb
  let em : FullMap M (extension_l M Z B U B G) := ⟨e,inj,full⟩
  have raw := rq_complement_in_generic CM O g gb inj full check real.1 oκ wκ hμ names power bound
    small pool gc pair₀ words₀ tree₀ measured
  have equal : ξ.bound = (fun j => [e w,e Y,e F,e T,e S].get j) :=
    funext (Fin.cases (qval_unique_l (val 0) (check _ _ (checked 0)))
      (Fin.cases (qval_unique_l (val 1) (check _ _ (checked 1)))
        (Fin.cases (qval_unique_l (val 2) (check _ _ (checked 2)))
          (Fin.cases (qval_unique_l (val 3) (check _ _ (checked 3)))
            (Fin.cases (qval_unique_l (val 4) (check _ _ (checked 4))) (fun j => j.elim0))))))
  apply (complement_sat_l ZE ξ).mpr
  change Complement ZE ξ.bound
  rw [equal]
  intro x fx
  have pos := recode_projection_image Z ZE em real.1 enc₀ words₀ words tree₀ nodes₀ x
  have neg := (recode_projection_image Z ZE em real.1 enc₁ gc.space words gc.tree₁ nodes₁ x).trans
    (raw x fx)
  exact ⟨fun hp hn => neg.mp hn (pos.mp hp),
    fun hn => Classical.byContradiction fun hp => hn (neg.mpr fun h => hp (pos.mpr h))⟩

/-- Produce the ground pair and the forcing certificate from the same
measured presentation at a completeness bound chosen for the poset. -/
theorem treeBaire_of_measured_presentations
    (CM : M.Models ZFC) (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    {w R A : M.Domain} (real : Baire_d (pairs CM) w R)
    (present : ∀ κ, M.IsOrdinal κ → M.mem w κ →
      ∃ (U_t Q F T : M.Domain) (d : RQNodeData (M := M) w R A κ),
        M.CardinalLessOrEqual (pairs CM) U_t w ∧
        RQOrbitPoolData (M := M) (ω := w) (P := d.X) (U_t := U_t) d ∧
        M.IsCartesianProduct (pairs CM) Q w d.X ∧ Fseq_space_d (pairs CM) w Q F ∧
        Tree_d F T ∧
        (∀ x, Fn0_d w w x → (M.mem x A ↔ Td_measured_projection_d w d.X Q T U_t x)) ∧
        (∀ x, Fn0_d w w x → (Tp_projection_d (pairs CM) w w Q F T x ↔ M.mem x A))) :
    TreeBaire (ZFC.models_zf_l CM) w R A := by
  intro B U order
  obtain ⟨W, S_B, W_B, μ, κ, pow, names, power, _, card, wκ, μκ, size, bound⟩ :=
    exists_rq_kappa_budget CM (B := B) real.1
  obtain ⟨U_t, Q, F, T, d, small, pool, pair, words, tree, measured, projected⟩ :=
    present κ card.1 wκ
  obtain ⟨gc⟩ := rq_ground_complement_of_pool CM real d card.1 wκ small pow size μκ
    pool measured projected
  exact rq_ground_pair_forcing CM count order real card.1 wκ μκ names power bound small
    (pool.toCompletePool (ZFC.models_zf_l CM) d card.1) gc pair words tree measured

#print axioms rq_ground_pair_forcing
#print axioms treeBaire_of_measured_presentations
#print axioms CoordInj.image
#print axioms recode_projection_image

end UltimateL.Sealing.Measure
