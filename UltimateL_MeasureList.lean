import UltimateL_MeasureWindow
import UltimateL_CaptureConstants

/-! # Small covers have enumerations inside the old model. -/
namespace UltimateL.MeasureStep
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal
open UltimateL.Prelim
universe u
variable {M : Structure.{u}} {θ A μ U ω η T X S δ Y f : M.Domain} (z : M.Models ZF)
local notation "K" => ZF.modelsKP z
local notation "I" => kp_pair_l (ZF.modelsKP z)
variable (rank : V_d (kp_pair_l (ZF.modelsKP z)) θ A) (lim : M.IsLimitOrdinal θ)
    (ne : Nonempty {x // M.mem x A})
local notation "N" => rt_model_l A ne
local notation "tr" => v_transitive_l I rank
local notation "J" => rt_pair_l (v_transitive_l I rank) ne (And.left z) (rank_pairs z rank lim)
local notation "win" => rank_window z rank lim

section
variable {𝒞 : OrderedPairConvention} (j : 𝒞.Interpretation M)


set_predicate Lists / lists_m (T δ Y η f) in M using j :=
  ⟪f ∈ T ∧ η ∈ δ ∧ Formula.satisfies_isBijectionFromTo_iff(f,η,Y)⟫
set_predicate ListsSome / listsSome_m (T δ Y η) in M using j :=
  ⟪∃ f, Lists(T,δ,Y,η,f)⟫
end

include rank lim in
theorem lists_iff (t d y l g : (N).Domain) :
    Lists J t d y l g ↔ Lists I t.val d.val y.val l.val g.val :=
  and_congr Iff.rfl (and_congr Iff.rfl
    (rt_bijection_l tr ne z.1 (KP.exists_pair K) (rank_pairs z rank lim) g l y))

include rank lim in
theorem old_list {r : M.Domain → M.Domain → Prop}
    (elem : Elem M r A X) (tx : M.mem T X) (dx : M.mem δ X) (yx : M.mem Y X)
    (h : Lists I T δ Y η f) :
    ∃ l g, M.mem l X ∧ M.mem g X ∧ Lists I T δ Y l g := by
  let na : Nonempty {x // M.mem x A} := ⟨⟨T,elem.1 _ tx⟩⟩
  let R := rt_model_l A na
  let pair := rt_pair_l tr na z.1 (rank_pairs z rank lim)
  have ext := rt_model_ext_l z.1 tr na
  let t : R.Domain := ⟨T,elem.1 _ tx⟩
  let d : R.Domain := ⟨δ,elem.1 _ dx⟩
  let y : R.Domain := ⟨Y,elem.1 _ yx⟩
  let ρ : Env R 3 := ⟨push t (push d (fun _ => y)),fun _ => t⟩
  let φ : Formula 1 4 := listsSome_m (𝒞 := kpair_convention_l) (.bound 1) (.bound 2) (.bound 3) .newest
  have read i : Formula.satisfies (ρ.push i) φ ↔ ListsSome pair t d y i :=
    listsSome_sat_l pair ext ..
  have old i : M.mem (ρ.bound i).val X := by
    refine Fin.cases tx (fun i => ?_) i
    refine Fin.cases dx (fun _ => yx) i
  let i : R.Domain := ⟨η,tr _ d.property _ h.2.1⟩
  let q : R.Domain := ⟨f,tr _ t.property _ h.1⟩
  obtain ⟨l,lx,hl⟩ := elem.witness (rt_presents na) φ (by simp -implicitDefEqProofs [φ]) ρ old
    ⟨i,(read i).mpr ⟨q,(lists_iff z rank lim na t d y i q).mpr h⟩⟩
  let ψ : Formula 1 5 := lists_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 3) (.bound 4)
    (.bound 1) .newest
  have get g : Formula.satisfies ((ρ.push l).push g) ψ ↔ Lists pair t d y l g := lists_sat_l pair ext ..
  obtain ⟨b,hb⟩ := (read l).mp hl
  have old' k : M.mem ((ρ.push l).bound k).val X := by
    refine Fin.cases lx (fun i => ?_) k
    simpa only [Env.push,fin_cases_succ] using old i
  obtain ⟨g,gx,hg⟩ := elem.witness (rt_presents na) ψ (by simp -implicitDefEqProofs [ψ])
    (ρ.push l) old' ⟨b,(get b).mpr hb⟩
  exact ⟨l.val,g.val,lx,gx,(lists_iff z rank lim na t d y l g).mp ((get g).mp hg)⟩

theorem make_list (w : Window M T) (card : M.IsCardinal I δ)
    (dt : M.mem δ T) (yt : M.mem Y T) (small : M.CardinalLess I Y δ) :
    ∃ η f, Lists I T δ Y η f := by
  obtain ⟨i,hi,size⟩ := ZF.ordinal_small_bound_l I z card.1 small
  obtain ⟨η,f,ed,_,bij⟩ := ZF.small_enumeration_l I z card hi size
  exact ⟨η,f,fn_mem z w (w.transitive _ dt _ ed) yt (fn0_of_function_l K bij.1.1),ed,bij⟩
end UltimateL.MeasureStep
