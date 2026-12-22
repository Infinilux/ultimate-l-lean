import UltimateL_PrelimTowerNames
import YesMetaZFC.Model.SetTheory.ProjectEmbedding
import YesMetaZFC.Model.SetTheory.TransitiveImage

/-! # The collapsed rank cut in Lemma 2.17
The ordinal on the small side of the comparison is the collapse of
λ⁺⁺, not necessarily λ⁺⁺ itself. Pull back cardinality by reflection
through a full inclusion and then by elementarity. Compare the two
ordinal representatives only inside a common transitive environment.
-/
namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u v w h
variable {M : Structure.{u}} {N : Structure.{v}} {W : Structure.{w}} {D : Structure.{h}}
    {j : M.Domain → N.Domain} {ι : N.Domain → W.Domain}
    {l : M.Domain → D.Domain} {r : W.Domain → D.Domain}
    {ω δ κ : M.Domain}

theorem elementary_mem (e : Pe_d (M := M) (N := N) j) {x y : M.Domain} :
    N.mem (j x) (j y) ↔ M.mem x y := by
  let ρ : Env M 2 := ⟨Fin.cases x (fun _ => y), fun _ => y⟩
  exact (e (.mem .newest (.bound 1) : Formula 1 2) ⟨rfl,rfl⟩ ρ).symm

theorem elementary_omega (e : Pe_d (M := M) (N := N) j) (hw : M.IsOmega ω) :
    N.IsOmega (j ω) := by
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  exact (Formula.satisfies_isOmega_iff (image_env_l j ρ) .newest).mp
    ((e _ (by simp -implicitDefEqProofs) ρ).mp
      ((Formula.satisfies_isOmega_iff ρ .newest).mpr hw))

theorem elementary_cardinal (m : M.Models KP) (n : N.Models KP)
    (e : Pe_d (M := M) (N := N) j) :
    M.IsCardinal (kp_pair_l m) κ ↔ N.IsCardinal (kp_pair_l n) (j κ) := by
  let ρ : Env M 1 := ⟨fun _ => κ, fun _ => κ⟩
  exact (Formula.satisfies_isCardinal_iff (kp_pair_l m) m.1 ρ .newest).symm.trans
    ((e _ (by simp -implicitDefEqProofs) ρ).trans
      (Formula.satisfies_isCardinal_iff (kp_pair_l n) n.1 (image_env_l j ρ) .newest))

theorem cardinal_of_ambient (m : M.Models KP) (n : N.Models KP) (w : W.Models KP)
    (e : Pe_d (M := M) (N := N) j) (inj : Function.Injective ι)
    (full : ∀ a y, W.mem y (ι a) ↔ ∃ x, N.mem x a ∧ ι x = y)
    (card : W.IsCardinal (kp_pair_l w) (ι (j κ))) : M.IsCardinal (kp_pair_l m) κ :=
  (elementary_cardinal m n e).mpr (KP.kp_cardinal_reflect_l n w ι inj full card)

/-- The full transitive copy of an ordinal is never above a possibly
non-full membership-preserving copy. No comparison of ambient types
is made until both maps land in D. -/
theorem ordinal_dominated (m : M.Models KP) (d : D.Models KP)
    (linj : Function.Injective l)
    (lfull : ∀ a y, D.mem y (l a) ↔ ∃ x, M.mem x a ∧ l x = y)
    (f : M.Domain → D.Domain) (pres : ∀ x y, M.mem x y → D.mem (f x) (f y))
    (acc : Acc M.mem κ) (ord : M.IsOrdinal κ) (fo : D.IsOrdinal (f κ)) :
    l κ = f κ ∨ D.mem (l κ) (f κ) := by
  induction acc with
  | intro κ _ ih =>
    have sub : D.MemberSubset (l κ) (f κ) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := (lfull κ y).mp hy
      have lt := pres x κ hx
      rcases ih x hx (ord.mem hx) (fo.mem lt) with eq | le
      · exact eq.symm ▸ lt
      · exact fo.transitive _ lt _ le
    rcases KP.ordinal_trichotomy_l d ((KP.kp_ord_image_l m d l linj lfull).mp ord) fo
      with eq | lt | gt
    · exact .inl eq
    · exact .inr lt
    · exact (KP.mem_irrefl_d d _ (sub _ gt)).elim

variable (m : M.Models KP) (n : N.Models KP) (Z : W.Models ZF)
    (e : Pe_d (M := M) (N := N) j) (inj : Function.Injective ι)
    (full : ∀ a y, W.mem y (ι a) ↔ ∃ x, N.mem x a ∧ ι x = y)
    {a : Parameters W}
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l (ZF.modelsKP Z)

include m n e inj full in
theorem collapsed_cardinal (data : a.RankData I)
    (cut : ι (j δ) = a.delta) (top : ι (j κ) = a.lamPlusPlus) (hw : M.IsOmega ω) :
    M.IsCardinal (kp_pair_l m) κ ∧ M.mem δ κ ∧ M.mem ω κ := by
  have card := cardinal_of_ambient m n K e inj full (κ := κ)
    (top.symm ▸ data.lamSuccSucc.1)
  have lt : W.mem a.delta a.lamPlusPlus :=
    data.lamSuccSucc.1.1.transitive _ data.lamSuccSucc.2.1 _
      (data.lamSucc.1.1.transitive _ data.lamSucc.2.1 _ data.deltaLam)
  have wo := KP.kp_omega_image_eq_l n K ι inj full (elementary_omega e hw) data.towerData.omega
  have small := data.lamSuccSucc.1.1.transitive _ lt _ data.above
  refine ⟨card, (elementary_mem e).mp ((KP.kp_mem_image_l ι inj full).mp ?_),
    (elementary_mem e).mp ((KP.kp_mem_image_l ι inj full).mp ?_)⟩
  · rw [cut, top]
    exact lt
  · rw [wo, top]
    exact small

include m n e inj full in
theorem collapsed_height (data : a.RankData I) (top : ι (j κ) = a.lamPlusPlus)
    (wf : WellFounded N.mem) (d : D.Models KP)
    (linj : Function.Injective l)
    (lfull : ∀ b y, D.mem y (l b) ↔ ∃ x, M.mem x b ∧ l x = y)
    (rinj : Function.Injective r)
    (rfull : ∀ b y, D.mem y (r b) ↔ ∃ x, W.mem x b ∧ r x = y) :
    (l κ = r a.lamPlusPlus ∨ D.mem (l κ) (r a.lamPlusPlus)) ∧ D.mem (l κ) (r a.theta) := by
  have card := cardinal_of_ambient m n K e inj full (κ := κ)
    (top.symm ▸ data.lamSuccSucc.1)
  have smallWF : WellFounded M.mem :=
    Subrelation.wf (fun {_ _} h => (elementary_mem e).mpr h) (InvImage.wf j wf)
  have ord := (KP.kp_ord_image_l K d r rinj rfull).mp data.lamSuccSucc.1.1
  have cmp := ordinal_dominated m d linj lfull (fun x => r (ι (j x)))
    (fun _ _ h => (KP.kp_mem_image_l r rinj rfull).mpr
      ((KP.kp_mem_image_l ι inj full).mpr ((elementary_mem e).mpr h)))
    (smallWF.apply κ) card.1 (top.symm ▸ ord)
  rw [top] at cmp
  have base := (add_omega_limit I Z data.towerData.omega data.lamSuccSucc.1.1 data.lowSum).1
  have th := data.thetaRegular.isCardinal.1
  have below := (KP.kp_mem_image_l r rinj rfull).mpr
    (th.transitive a.lowHeight data.thetaAbove _ base)
  refine ⟨cmp, ?_⟩
  rcases cmp with eq | lt
  · exact eq.symm ▸ below
  · exact ((KP.kp_ord_image_l K d r rinj rfull).mp th).transitive _ below _ lt

include n e inj full in
/-- Combine the reflected cardinal with the rank-window theorem.
The model M is the collapsed universe in this interface. -/
theorem collapsed_tower_names (zm : M.Models ZF)
    (data : a.RankData I) (cut : ι (j δ) = a.delta) (top : ι (j κ) = a.lamPlusPlus)
    {k : Kind} {V P R : M.Domain} {G : M.Domain → Prop}
    (T : Tower (kp_pair_l (ZF.modelsKP zm)) k ω δ V P R)
    (g : Generic_d M P R P G) :
    ∃ (b : M.Domain) (u : M.Domain → (extension_l M zm P R P G).Domain)
      (A : M.Domain) (Y : (extension_l M zm P R P G).Domain),
      G b ∧ (∀ x t, Check_d M b x t → Qval_d M P R P G t (u x)) ∧
      Function.Injective u ∧
      (∀ x y, (extension_l M zm P R P G).mem y (u x) ↔ ∃ t, M.mem t x ∧ u t = y) ∧
      V_d (kp_pair_l (ZF.modelsKP zm)) κ A ∧
      V_d (kp_pair_l (ZF.modelsKP (preserves_zf_l T.order zm g))) (u κ) Y ∧
      ∀ x, (extension_l M zm P R P G).mem x Y ↔ ∃ t, M.mem t A ∧ Qval_d M P R P G t x := by
  obtain ⟨card, lt, above⟩ :=
    collapsed_cardinal (ZF.modelsKP zm) n Z e inj full data cut top T.omega
  obtain ⟨A, rank⟩ := ZF.v_exists_l _ zm card.1
  obtain ⟨b, u, Y, gb, ec, ei, ef, ry, read⟩ := T.name_cover zm above card lt rank g
  exact ⟨b, u, A, Y, gb, ec, ei, ef, rank, ry, read⟩

end UltimateL.Prelim
