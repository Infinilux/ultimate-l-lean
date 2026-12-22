import UltimateL_CaptureTheorem
import UltimateL_CaptureSkolem

/-!
# Claim 2.8.1 using genuine internal elementary models

A bad set contains *all* small subsets of B with no internal elementary
end-extension capturing E. It is constructed by Separation. No implication
from external to internal elementarity is needed: the target witness will
be closed under a native Skolem choice graph. The present module gives the
source syntax, the truthful transfer and the auxiliary closure principle.
-/

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim

universe u v
variable {M : Structure.{u}} {N : Structure.{v}} {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation M)
    {k : Kind} {ω κ R B E a S X A W F : M.Domain}

set_predicate FullGood / fullGoodFormula (ω κ B W E J) in M using I :=
  ⟪∃ Y, InternalElem(ω, B, W, Y) ∧ Formula.satisfies_cardinalLess_iff(Y, κ) ∧
    endExtensionCode(κ, Y, J) ∧ Ch_capture_d(E, Y)⟫

set_predicate CountGood / countGoodFormula (ω κ B W E J) in M using I :=
  ⟪∃ Y, InternalElem(ω, B, W, Y) ∧ Formula.satisfies_cardinalLessOrEqual_iff(Y, ω) ∧
    endExtensionCode(κ, Y, J) ∧ Ch_capture_d(E, Y)⟫

def NativeGood (k : Kind) (ω κ B W E J : M.Domain) : Prop :=
  ∃ Y, InternalElem I ω B W Y ∧ Small I k ω κ Y ∧ EndExt M κ (V_d I) Y J ∧ Ch_capture_d E Y

def NativeBad (k : Kind) (ω κ B W E a : M.Domain) : Prop :=
  ∀ J, M.mem J a ↔ Sub M J B ∧ Small I k ω κ J ∧ ¬ NativeGood I k ω κ B W E J

theorem full_iff (ω κ B W E J : M.Domain) :
    FullGood I ω κ B W E J ↔ NativeGood I .full ω κ B W E J := by
  apply exists_congr
  intro Y
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr (endExtensionCode_iff I κ Y J) Iff.rfl))

theorem count_iff (ω κ B W E J : M.Domain) :
    CountGood I ω κ B W E J ↔ NativeGood I .countable ω κ B W E J := by
  apply exists_congr
  intro Y
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr (endExtensionCode_iff I κ Y J) Iff.rfl))

theorem native_bad_exists (Z : M.Models ZF) (k : Kind) (ω κ B W E : M.Domain) :
    ∃ a, NativeBad I k ω κ B W E a := by
  cases k with
  | full =>
    obtainₛ a, h := ⟪J ∈ 𝒫(B) | Formula.satisfies_cardinalLess_iff(J,κ) ∧
      ¬ FullGood(ω,κ,B,W,E,J)⟫ using I
    exact ⟨a, fun J => (h J).trans (and_congr Iff.rfl
      (and_congr Iff.rfl (not_congr (full_iff I ω κ B W E J))))⟩
  | countable =>
    obtainₛ a, h := ⟪J ∈ 𝒫(B) | Formula.satisfies_cardinalLessOrEqual_iff(J,ω) ∧
      ¬ CountGood(ω,κ,B,W,E,J)⟫ using I
    exact ⟨a, fun J => (h J).trans (and_congr Iff.rfl
      (and_congr Iff.rfl (not_congr (count_iff I ω κ B W E J))))⟩

variable {I}

theorem NativeGood.external (Z : M.Models ZF) (hw : M.IsOmega ω)
    (tr : M.TransitiveSet B) (good : NativeGood I k ω κ B W E X) :
    Good I k ω κ (fun x y => Rd_entry_d x y W) B E X := by
  obtain ⟨Y,ey,sy,ext,cap⟩ := good
  exact ⟨Y,ey.external I Z hw tr,sy,ext,cap⟩

theorem native_image {j : M.Domain → N.Domain} (el : Elementary M N j)
    (K : M.Models KP) (L : N.Models KP) (k : Kind) (ω κ B W E x : M.Domain) :
    NativeGood (kp_pair_l L) k (j ω) (j κ) (j B) (j W) (j E) (j x) ↔
    NativeGood (kp_pair_l K) k ω κ B W E x := by
  let a : Fin 6 → M.Domain := push ω (push κ (push B (push W (push E (fun _ => x)))))
  let ρ : Env M 6 := ⟨a,fun _ => x⟩
  let τ : Env N 6 := ⟨fun i => j (a i),fun _ => j x⟩
  let I' := kp_pair_l K
  let J' := kp_pair_l L
  cases k with
  | full =>
    let φ : Formula 1 6 := fullGoodFormula (𝒞 := kpair_convention_l)
      (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    have fc : φ.FreeClosed := by simp -implicitDefEqProofs [φ]
    refine (full_iff J' _ _ _ _ _ _).symm.trans (Iff.trans ?_ (full_iff I' _ _ _ _ _ _))
    exact (fullGoodFormula_sat_l J' L.1 τ ..).symm.trans
      ((el φ fc ρ τ (fun _ => rfl)).trans (fullGoodFormula_sat_l I' K.1 ρ ..))
  | countable =>
    let φ : Formula 1 6 := countGoodFormula (𝒞 := kpair_convention_l)
      (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    have fc : φ.FreeClosed := by simp -implicitDefEqProofs [φ]
    refine (count_iff J' _ _ _ _ _ _).symm.trans (Iff.trans ?_ (count_iff I' _ _ _ _ _ _))
    exact (countGoodFormula_sat_l J' L.1 τ ..).symm.trans
      ((el φ fc ρ τ (fun _ => rfl)).trans (countGoodFormula_sat_l I' K.1 ρ ..))

/-- A single internal scalar operation suffices for *all* internally
coded formulas, provided the submodel is closed under that operation. -/
theorem scalar_elementarity (I : 𝒞.Interpretation M) (C : M.Models ZFC)
    (hw : M.IsOmega ω) (tr : M.TransitiveSet B)
    (ne : ∃ x, M.mem x B) (wb : Sub M W B) :
    ∃ S F, Fseq_space_d I ω B S ∧ M.IsSetFunctionFromTo I F S B ∧
      ∀ Y, Sub M Y B → Fs_closed_d I ω F Y → InternalElem I ω B W Y := by
  obtain ⟨D,T,G,S,sk,seq,prod,int⟩ := skolem_exists I C hw tr ne wb
  let Z := ZFC.models_zf_l C
  let K := ZF.modelsKP Z
  obtain ⟨u,ub⟩ := ne
  obtain ⟨U,finite,spec⟩ := ZF.finite_params_l I Z hw (fun _ : Fin 1 => u)
  have sub : M.MemberSubset U B := by
    intro x hx
    obtain ⟨i, rfl⟩ := (spec x).mp hx
    exact ub
  have su := ZF.finite_countable_l I Z hw finite
  obtain ⟨Q,H,dom,fn,eq⟩ := ft_rules_l I C hw seq prod sk.fn sk.count sub su
    (Sub.refl M B) ((spec u).mpr ⟨0,rfl⟩) ub seq
  obtain ⟨F,ff,closed⟩ := fc_scalar_l I Z hw seq dom fn
  refine ⟨S,F,seq,ff,?_⟩
  intro Y yb close
  obtain ⟨O, un⟩ := KP.exists_unionOfTwo K U Y
  have oa : M.MemberSubset O B := fun x h => ((un x).mp h).elim (sub x) (yb x)
  obtain ⟨_, _, P, _, _, _, _, _, hull⟩ := ZF.fc_hull_chain_l I Z hw (T := T) sk.fn oa
  have seed : Fc_seed_d I ω B T G U Y P := by
    refine ⟨fun x h => hull.1 x ((un x).mpr (Or.inl h)),
      fun x h => hull.1 x ((un x).mpr (Or.inr h)), hull.2.1, hull.2.2.1, ?_⟩
    intro V uv yv c
    exact hull.2.2.2 V (fun x h => ((un x).mp h).elim (uv x) (yv x)) c
  have share := eq Y P yb (closed Y yb close) seed
  have yp : Y = P := K.1.eq_of_same_members Y P (fun x => (share x).trans
    ⟨fun h => h.1, fun h => ⟨h, hull.2.1 x h⟩⟩)
  exact yp.symm ▸ int P hull.2.1 hull.2.2.1

theorem closed_trace {r : M.Domain → M.Domain → Prop}
    {Y : M.Domain} (K : M.Models KP) (std : Omega_std_d ω)
    (tr : M.TransitiveSet A) (ex : Elem M r A X) (fx : M.mem F X)
    (fn : M.IsSetFunctionFromTo (kp_pair_l K) F S B) (tj : Trace M X B Y) :
    Fs_closed_d (kp_pair_l K) ω F Y := by
  intro n s x hn hs e
  have sA : M.mem s A := by
    obtain ⟨p,⟨t,_,ht,_,pp⟩,pg⟩ := e
    exact tr _ (tr p (tr F (ex.1 _ fx) p pg) _ ((pp t).mpr (Or.inl rfl))) _ ((ht _).mpr rfl)
  obtain ⟨k,num⟩ := std n hn
  have sx := tuple_mem K ex tr sA num (hs.mono_target_l _ tj.left)
  exact (tj _).mpr ⟨graph_value_mem K ex tr sx fx fn.1 e, fn.output_mem_of_pairMember e⟩


namespace TransitiveCopy
variable {back : N.Domain → M.Domain}

theorem numeral (inc : TransitiveCopy N M back) (K : M.Models KP) (L : N.Models KP)
    {n : Nat} {x : N.Domain} {y : M.Domain} (hx : Num_d n x) (hy : Num_d n y) :
    back x = y := by
  induction n using Nat.strongRecOn generalizing x y with
  | ind n ih =>
    apply K.1.eq_of_same_members
    intro z
    constructor
    · intro hz
      obtain ⟨w,wx,rfl⟩ := inc.at_mem hz
      obtain ⟨i,wi⟩ := (num_members_l L.1 hx).mp wx
      obtain ⟨t,ti⟩ := num_exists_l K i.val
      rw [ih i.val i.isLt wi ti]
      exact (num_members_l K.1 hy).mpr ⟨i,ti⟩
    · intro hz
      obtain ⟨i,zi⟩ := (num_members_l K.1 hy).mp hz
      obtain ⟨t,ti⟩ := num_exists_l L i.val
      rw [← ih i.val i.isLt ti zi]
      exact (inc.mem _ _).mpr ((num_members_l L.1 hx).mpr ⟨i,ti⟩)

theorem omega_std (inc : TransitiveCopy N M back) (K : M.Models KP) (L : N.Models KP)
    {w : N.Domain} (eq : back w = ω) (std : Omega_std_d ω) : Omega_std_d w := by
  intro x hx
  have h := (inc.mem _ _).mpr hx
  rw [eq] at h
  obtain ⟨n,he⟩ := std _ h
  obtain ⟨t,ti⟩ := num_exists_l L n
  have tx : t = x := inc.inj (inc.numeral K L ti he)
  exact ⟨n, tx ▸ ti⟩

end TransitiveCopy
end UltimateL.CaptureModel
