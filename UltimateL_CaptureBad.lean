import UltimateL_CaptureLocal

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim

universe u
variable {M : Structure.{u}} {r : M.Domain → M.Domain → Prop}
    {n m k : Nat} {A X Y U x y z ω κ W R G B T D : M.Domain}

variable {θ δ b E F V S m₀ : M.Domain}
local notation "rd(" W ")" => (fun x y => Rd_entry_d x y W)
local notation "pairs(" Z ")" => kp_pair_l (ZF.modelsKP Z)


variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {k : Kind} {a H : M.Domain}

def LocalGood (k : Kind) (ω δ B F E H : M.Domain) : Prop :=
  ∃ Y, LocalClosure B Y ∧ Small I k ω δ Y ∧ LocalEnd δ B F Y H ∧ Ch_capture_d E Y

def LocalBad (k : Kind) (ω δ B F E a : M.Domain) : Prop :=
  ∀ H, M.mem H a ↔ Sub M H B ∧ Small I k ω δ H ∧ ¬ LocalGood I k ω δ B F E H

set_predicate LocalFullBad / localFullBadCode (δ B F E a) in M using I :=
  ⟪∀ H, H ∈ a ↔ H ⊆ B ∧ Formula.satisfies_cardinalLess_iff(H, δ) ∧
    ¬ (∃ Y, LocalClosure(B, Y) ∧ Formula.satisfies_cardinalLess_iff(Y, δ) ∧
       LocalEnd(δ, B, F, Y, H) ∧ Ch_capture_d(E, Y))⟫

set_predicate LocalCountBad / localCountBadCode (ω δ B F E a) in M using I :=
  ⟪∀ H, H ∈ a ↔ H ⊆ B ∧ Formula.satisfies_cardinalLessOrEqual_iff(H, ω) ∧
    ¬ (∃ Y, LocalClosure(B, Y) ∧ Formula.satisfies_cardinalLessOrEqual_iff(Y, ω) ∧
       LocalEnd(δ, B, F, Y, H) ∧ Ch_capture_d(E, Y))⟫

noncomputable def badCode (𝒞 : OrderedPairConvention) (k : Kind) (ω δ B F E a : Term n) : Formula 1 n :=
  match k with
  | .full => localFullBadCode (𝒞 := 𝒞) δ B F E a
  | .countable => localCountBadCode (𝒞 := 𝒞) ω δ B F E a

theorem badCode_sat (ext : Extensional M) (k : Kind) (ρ : Env M n)
    (w d b f e t : Term n) :
    Formula.satisfies ρ (badCode 𝒞 k w d b f e t) ↔
      LocalBad I k (w.eval ρ) (d.eval ρ) (b.eval ρ) (f.eval ρ) (e.eval ρ) (t.eval ρ) := by
  cases k with
  | full =>
    exact localFullBadCode_sat_l I ext ρ d b f e t
  | countable => exact localCountBadCode_sat_l I ext ρ w d b f e t

theorem local_bad_exists (Z : M.Models ZF) (k : Kind) (ω δ B F E : M.Domain) :
    ∃ a, LocalBad I k ω δ B F E a := by
  cases k with
  | full =>
    obtainₛ a, h := ⟪H ∈ 𝒫(B) | Formula.satisfies_cardinalLess_iff(H,δ) ∧
      ¬ (∃ Y, LocalClosure(B, Y) ∧ Formula.satisfies_cardinalLess_iff(Y, δ) ∧
       LocalEnd(δ, B, F, Y, H) ∧ Ch_capture_d(E, Y))⟫ using I
    exact ⟨a,h⟩
  | countable =>
    obtainₛ a, h := ⟪H ∈ 𝒫(B) | Formula.satisfies_cardinalLessOrEqual_iff(H,ω) ∧
      ¬ (∃ Y, LocalClosure(B, Y) ∧ Formula.satisfies_cardinalLessOrEqual_iff(Y, ω) ∧
       LocalEnd(δ, B, F, Y, H) ∧ Ch_capture_d(E, Y))⟫ using I
    exact ⟨a,h⟩

section
variable (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I₀" => kp_pair_l (ZF.modelsKP Z)
variable (rank : V_d (kp_pair_l (ZF.modelsKP Z)) θ A) (lim : M.IsLimitOrdinal θ)
    (ne : Nonempty {x // M.mem x A})
local notation "N" => rt_model_l A ne
local notation "J" => rt_pair_l (v_transitive_l I₀ rank) ne (And.left Z) (rank_pairs Z rank lim)

theorem rank_good_iff (w d b f e h : (N).Domain) :
    LocalGood J k w d b f e h ↔ LocalGood I₀ k w.val d.val b.val f.val e.val h.val := by
  have tr := v_transitive_l I₀ rank
  have c := relative_closure tr ne Z.1
  have s := rank_small_iff Z rank lim ne k
  have t := relative_end tr ne Z.1
  have r := relative_capture tr ne
  constructor
  · rintro ⟨y,cy,sy,ty,ry⟩
    exact ⟨y.val,(c b y).mp cy,(s w d y).mp sy,(t d b f y h).mp ty,(r e y).mp ry⟩
  · rintro ⟨Y,cy,sy,ty,ry⟩
    let y : (N).Domain := ⟨Y, v_subset_mem_l I₀ rank b.property cy.1⟩
    exact ⟨y,(c b y).mpr cy,(s w d y).mpr sy,(t d b f y h).mpr ty,(r e y).mpr ry⟩

theorem rank_bad_iff (w d b f e a' : (N).Domain) :
    LocalBad J k w d b f e a' ↔ LocalBad I₀ k w.val d.val b.val f.val e.val a'.val := by
  have tr := v_transitive_l I₀ rank
  have law (h : (N).Domain) :
      (Sub (N) h b ∧ Small J k w d h ∧ ¬LocalGood J k w d b f e h) ↔
      (Sub M h.val b.val ∧ Small I₀ k w.val d.val h.val ∧
        ¬LocalGood I₀ k w.val d.val b.val f.val e.val h.val) :=
    and_congr (rt_member_subset_l tr ne h b)
      (and_congr (rank_small_iff Z rank lim ne k w d h)
        (not_congr (rank_good_iff Z rank lim ne w d b f e h)))
  constructor
  · intro l H
    constructor
    · intro h
      let t : (N).Domain := ⟨H,tr _ a'.property _ h⟩
      exact (law t).mp ((l t).mp h)
    · intro h
      let t : (N).Domain := ⟨H,v_subset_mem_l I₀ rank b.property h.1⟩
      exact (l t).mpr ((law t).mpr h)
  · exact fun l h => (l h.val).trans (law h).symm

include rank lim in
/-- The smaller bad family is definable from the five named parameters.
No correctness of the rank about arbitrary first-order satisfaction, or
even about the existence of powersets outside it, is assumed. -/
theorem local_bad_named (ex : Elem M r A X)
    (ox : M.mem ω X) (dx : M.mem δ X) (bx : M.mem B X)
    (fx : M.mem F X) (ex' : M.mem E X) (bad : LocalBad I₀ k ω δ B F E a) :
    M.mem a X := by
  obtain ⟨P,hp⟩ := ZF.exists_powerSet Z B
  have pa := v_power_mem_l I₀ rank lim (ex.1 _ bx) hp
  have aa := v_subset_mem_l I₀ rank pa (B := a) (fun U h => (hp U).mpr ((bad U).mp h).1)
  let na : Nonempty {x // M.mem x A} := ⟨⟨ω,ex.1 _ ox⟩⟩
  let L := rt_model_l A na
  let J' := rt_pair_l (v_transitive_l I₀ rank) na Z.1 (rank_pairs Z rank lim)
  let w : L.Domain := ⟨ω,ex.1 _ ox⟩
  let d : L.Domain := ⟨δ,ex.1 _ dx⟩
  let b : L.Domain := ⟨B,ex.1 _ bx⟩
  let f : L.Domain := ⟨F,ex.1 _ fx⟩
  let e : L.Domain := ⟨E,ex.1 _ ex'⟩
  let ρ : Env L 5 := ⟨push w (push d (push b (push f (fun _ => e)))),fun _ => w⟩
  have named : ∀ i, M.mem (ρ.bound i).val X :=
    Fin.cases ox (Fin.cases dx (Fin.cases bx (Fin.cases fx (fun _ => ex'))))
  let φ : Formula 1 6 := badCode kpair_convention_l k
    (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
  have closed : φ.FreeClosed := by
    cases k <;> simp -implicitDefEqProofs [φ,badCode]
  have read (t : L.Domain) : Formula.satisfies (ρ.push t) φ ↔ LocalBad I₀ k ω δ B F E t.val :=
    (badCode_sat J' (rt_model_ext_l Z.1 (v_transitive_l I₀ rank) na) k
      (ρ.push t) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest).trans
        (rank_bad_iff Z rank lim na w d b f e t)
  obtain ⟨t,tx,ht⟩ := ex.witness (rt_presents na) φ closed ρ named
    ⟨⟨a,aa⟩,(read ⟨a,aa⟩).mpr bad⟩
  have eq : t.val = a :=
    Z.1.eq_of_same_members _ _ (fun x => ((read t).mp ht x).trans (bad x).symm)
  exact eq ▸ tx

/-- The bad family defined with the weaker closure axioms is contained
in the internal elementary-model bad family, not conversely. -/
theorem local_nonstationary {a' : M.Domain} (hw : M.IsOmega ω)
    (vr : V_d I₀ δ R) (tb : M.TransitiveSet B) (rb : Sub M R B)
    (levels : ∀ β, M.mem β δ → ∀ U, Rd_entry_d β U F ↔ V_d I₀ β U)
    (bad : LocalBad I₀ k ω δ B F E a) (nat : NativeBad I₀ k ω δ B W E a')
    (ns : ¬ Fs_stationary_d I₀ ω B S a') :
    ¬ Fs_stationary_d I₀ ω B S a := by
  have sub : Sub M a a' := by
    intro H hm
    obtain ⟨s,sm,no⟩ := (bad H).mp hm
    refine (nat H).mpr ⟨s,sm,?_⟩
    intro h
    obtain ⟨Y,ey,sy,ext,cap⟩ := h.external Z hw tb
    exact no ⟨Y,localClosure_of_elem K tb ey,sy,(localEnd_iff Z vr rb levels).mpr ext,cap⟩
  rintro ⟨seq,_,⟨t,ht⟩,meet⟩
  apply ns
  refine ⟨seq,fun U h => ((nat U).mp h).1,⟨t,sub _ ht⟩,?_⟩
  intro g h
  obtain ⟨x,hx,closed⟩ := meet g h
  exact ⟨x,sub _ hx,closed⟩

end
end UltimateL.CaptureModel
