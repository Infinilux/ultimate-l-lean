import UltimateL_SteelCofinalHelpers
import UltimateL_SteelWadge

/-!
# Track 7: Algebraic closure and `CountablePresentation` packaging for `GroundCofinal`

Builds on `UltimateL_SteelCofinalHelpers` and `UltimateL_SteelWadge` to provide:
1. Full `ℤ/2`-graded composition algebra for `(Reduces, FlipReduces)`.
2. `countable_wadge_flip` and `countable_wadge_either` (no `WF` or `UB` hypothesis on `A`).
3. `countable_steel_of_either_cofinal` and `steel_of_ground_cofinal_either`.
4. `ground_cofinal_iff_steel_and_image_cofinal` (conditional on forward `TopPhi` in `D`),
   plus the unconditional factoring lemma `ground_cofinal_of_steel_and_image_cofinal`.
-/

namespace UltimateL.Sealing.Reduction
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro UltimateL.Intro.Wadge
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w R A A' B B' C : M.Domain}

/-- Either positive or negative (flip) Wadge reduction. -/
def EitherReduces (w R A B : M.Domain) : Prop :=
  Reduces (M := M) w R A B ∨ FlipReduces (M := M) w R A B

theorem flip_reduces_congr (red : FlipReduces (M := M) w R A B)
    (hA : ∀ x, M.mem x R → (M.mem x A ↔ M.mem x A'))
    (hB : ∀ y, M.mem y R → (M.mem y B ↔ M.mem y B')) :
    FlipReduces (M := M) w R A' B' := by
  obtain ⟨h, mh, law⟩ := red
  exact ⟨h, mh, fun x hx y hy xy =>
    (hA x hx).symm.trans ((law x hx y hy xy).trans (not_congr (hB y hy)))⟩

theorem either_reduces_refl (real : Baire_d I w R) : EitherReduces (M := M) w R A A :=
  .inl (reduces_refl Z real)

theorem either_reduces_congr (red : EitherReduces (M := M) w R A B)
    (hA : ∀ x, M.mem x R → (M.mem x A ↔ M.mem x A'))
    (hB : ∀ y, M.mem y R → (M.mem y B ↔ M.mem y B')) :
    EitherReduces (M := M) w R A' B' :=
  red.elim (fun r => .inl (reduces_congr r hA hB)) (fun f => .inr (flip_reduces_congr f hA hB))

private theorem compose_maps (real : Baire_d I w R) {h₁ h₂ : M.Domain}
    (mh₁ : Map (M := M) w R h₁) (mh₂ : Map (M := M) w R h₂) :
    ∃ h, Map (M := M) w R h ∧
      ∀ x, M.mem x R → ∀ z, M.mem z R → Rd_entry_d (M := M) x z h →
        ∃ y, M.mem y R ∧ Rd_entry_d (M := M) x y h₁ ∧ Rd_entry_d (M := M) y z h₂ := by
  obtain ⟨h, hc⟩ := cp0_exists_l (ZF.modelsKP Z) mh₁.1 mh₂.1
  have split {x z} (hx : M.mem x R) (xz : Rd_entry_d (M := M) x z h) :
      ∃ y, M.mem y R ∧ Rd_entry_d (M := M) x y h₁ ∧ Rd_entry_d (M := M) y z h₂ := by
    obtain ⟨y, hy, z', _, xy, yz', xz'⟩ := hc.2 x hx
    have hz_eq : z' = z := hc.1.2.2 x hx z' (hc.1.bound_l xz').2 z (hc.1.bound_l xz).2 xz' xz
    subst hz_eq
    exact ⟨y, hy, xy, yz'⟩
  refine ⟨h, ⟨hc.1, ?_⟩, fun x hx z _ xz => split hx xz⟩
  intro x hx z hz xz i hi
  obtain ⟨y, hy, xy, yz⟩ := split hx xz
  obtain ⟨m, hm, d₂⟩ := mh₂.2 y hy z hz yz i hi
  obtain ⟨n, hn, d₁⟩ := prefix_modulus Z real mh₁ hx hy xy m hm
  refine ⟨n, hn, fun u hu v hv uv near => ?_⟩
  obtain ⟨t, ht, ut, tv⟩ := split hu uv
  exact d₂ t ht v hv tv (d₁ u hu t ht ut near)

theorem reduces_trans_flip (real : Baire_d I w R)
    (r₁ : Reduces (M := M) w R A B) (r₂ : FlipReduces (M := M) w R B C) :
    FlipReduces (M := M) w R A C := by
  obtain ⟨h₁, mh₁, l₁⟩ := r₁
  obtain ⟨h₂, mh₂, l₂⟩ := r₂
  obtain ⟨h, mh, split⟩ := compose_maps Z real mh₁ mh₂
  refine ⟨h, mh, fun x hx z hz xz => ?_⟩
  obtain ⟨y, hy, xy, yz⟩ := split x hx z hz xz
  exact (l₁ x hx y hy xy).trans (l₂ y hy z hz yz)

theorem flip_trans_reduces (real : Baire_d I w R)
    (r₁ : FlipReduces (M := M) w R A B) (r₂ : Reduces (M := M) w R B C) :
    FlipReduces (M := M) w R A C := by
  obtain ⟨h₁, mh₁, l₁⟩ := r₁
  obtain ⟨h₂, mh₂, l₂⟩ := r₂
  obtain ⟨h, mh, split⟩ := compose_maps Z real mh₁ mh₂
  refine ⟨h, mh, fun x hx z hz xz => ?_⟩
  obtain ⟨y, hy, xy, yz⟩ := split x hx z hz xz
  exact (l₁ x hx y hy xy).trans (not_congr (l₂ y hy z hz yz))

theorem flip_trans_flip (real : Baire_d I w R)
    (r₁ : FlipReduces (M := M) w R A B) (r₂ : FlipReduces (M := M) w R B C) :
    Reduces (M := M) w R A C := by
  obtain ⟨h₁, mh₁, l₁⟩ := r₁
  obtain ⟨h₂, mh₂, l₂⟩ := r₂
  obtain ⟨h, mh, split⟩ := compose_maps Z real mh₁ mh₂
  refine ⟨h, mh, fun x hx z hz xz => ?_⟩
  obtain ⟨y, hy, xy, yz⟩ := split x hx z hz xz
  exact (l₁ x hx y hy xy).trans ((not_congr (l₂ y hy z hz yz)).trans Classical.not_not)

theorem either_reduces_trans (real : Baire_d I w R)
    (r₁ : EitherReduces (M := M) w R A B) (r₂ : EitherReduces (M := M) w R B C) :
    EitherReduces (M := M) w R A C := by
  rcases r₁ with r₁ | f₁ <;> rcases r₂ with r₂ | f₂
  · exact .inl (reduces_trans Z real r₁ r₂)
  · exact .inr (reduces_trans_flip Z real r₁ f₂)
  · exact .inr (flip_trans_reduces Z real f₁ r₂)
  · exact .inl (flip_trans_flip Z real f₁ f₂)

end UltimateL.Sealing.Reduction

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro UltimateL.Maximality
open Reduction
universe u

/-- Transfer `ComplIn` from `M` to `N` via `Elementary j`, and from `N` to `D` via `FullMap`. -/
theorem complIn_image {N D : Structure.{u}}
    (j : N.Domain → D.Domain) (el : Elementary j)
    {R b b' : N.Domain} (comp : ComplIn (M := N) R b b') :
    ComplIn (M := D) (j R) (j b) (j b') := by
  let ρ : Env N 3 := ⟨fun n => [R, b, b'].get n, fun _ => R⟩
  exact (complIn_sat_l (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 2)).mp
    ((el _ (complIn_m_freeClosed _ _ _ rfl rfl rfl) ρ).mp
      ((complIn_sat_l ρ (.bound 0) (.bound 1) (.bound 2)).mpr comp))

theorem complIn_fullMap {N D : Structure.{u}} (i : FullMap N D)
    {R b b' : N.Domain} (comp : ComplIn (M := N) R b b') :
    ComplIn (M := D) (i.map R) (i.map b) (i.map b') := by
  intro y hy
  obtain ⟨y', hy', rfl⟩ := (i.full R y).mp hy
  exact i.mem.trans ((comp y' hy').trans (not_congr i.mem.symm))

section Countable
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => pairs C
variable {w δ V P U : M.Domain} {J : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P U P J)
    (hw : M.IsOmega w) (wd : Woodin_d I δ) (rank : V_d I δ V)
    (carrier : Ct_carrier_d I w V P) (a : CountablePresentation C order g)
local_alias "D" => extension_l M Z P U P J
local_alias "CN" => ft_models_zfc_l C hw rank (Ct_carrier_d.refines_l I carrier) order g

include hw wd rank carrier in
/-- Flip-reduction version of `countable_wadge`: if `B ∈ i(j(Γ))` and `A`
flip-reduces to `B`, then `A ∈ i(j(Γ))`. No `WF` or `UB` hypothesis on `A`. -/
theorem countable_wadge_flip {R Γ : M.Domain} (real : Baire_d I w R)
    (good : TopGamma (M := M) w R Γ) {A B : D.Domain}
    (sub : D.MemberSubset A (a.i.map (a.j R))) (mem : D.mem B (a.i.map (a.j Γ)))
    (red : FlipReduces (M := D) (a.i.map (a.j w)) (a.i.map (a.j R)) A B) :
    D.mem A (a.i.map (a.j Γ)) := by
  have el : Elementary a.j := countable_elementary C order g hw rank carrier a
  have gamma := (topGamma_iff_gamma Z real (theorem32 C)).mp good
  let L := ZFC.models_zf_l CN
  obtain ⟨small, gn⟩ := gamma_elementary Z L a.j el real gamma
  have topN : TopGamma (M := _ ) (a.j w) (a.j R) (a.j Γ) :=
    (topGamma_iff_gamma L small (theorem32 CN)).mpr gn
  obtain ⟨b, hb, rfl⟩ := (a.i.full (a.j Γ) B).mp mem
  obtain ⟨b', hb', compN⟩ := ground_compl L small topN hb
  have compD := complIn_fullMap a.i compN
  exact countable_wadge C order g hw wd rank carrier a real good sub
    (a.i.mem.mpr hb') (reduces_of_flip_compl red compD)

include hw wd rank carrier in
/-- Either positive or flip reduction to `B ∈ i(j(Γ))` places `A ∈ i(j(Γ))`. -/
theorem countable_wadge_either {R Γ : M.Domain} (real : Baire_d I w R)
    (good : TopGamma (M := M) w R Γ) {A B : D.Domain}
    (sub : D.MemberSubset A (a.i.map (a.j R))) (mem : D.mem B (a.i.map (a.j Γ)))
    (red : EitherReduces (M := D) (a.i.map (a.j w)) (a.i.map (a.j R)) A B) :
    D.mem A (a.i.map (a.j Γ)) :=
  red.elim
    (countable_wadge C order g hw wd rank carrier a real good sub mem)
    (countable_wadge_flip C order g hw wd rank carrier a real good sub mem)

include hw wd rank carrier in
/-- Strengthened `countable_steel_of_cofinal`: accepts positive or flip reductions. -/
theorem countable_steel_of_either_cofinal {R Γ : M.Domain} (real : Baire_d I w R)
    (good : TopGamma (M := M) w R Γ) (family : D.Domain → Prop)
    (inside : ∀ B, family B → D.mem B (a.i.map (a.j Γ)))
    (cofinal : ∀ A, D.MemberSubset A (a.i.map (a.j R)) →
      UniversalBaire (M := D) (a.i.map (a.j w)) (a.i.map (a.j R)) A →
      ∃ B, family B ∧ EitherReduces (M := D) (a.i.map (a.j w)) (a.i.map (a.j R)) A B) :
    SteelInclusion C order g a (w := w) R Γ := by
  intro A sub ub
  obtain ⟨B, hB, red⟩ := cofinal A sub ub
  exact countable_wadge_either C order g hw wd rank carrier a real good sub (inside B hB) red

include hw wd rank carrier in
/-- Specialized to the ground-image family `{i(j(b)) | b ∈ Γ}`. -/
theorem countable_steel_of_ground_either {R Γ : M.Domain} (real : Baire_d I w R)
    (good : TopGamma (M := M) w R Γ)
    (cofinal : ∀ A, D.MemberSubset A (a.i.map (a.j R)) →
      UniversalBaire (M := D) (a.i.map (a.j w)) (a.i.map (a.j R)) A →
      ∃ b, M.mem b Γ ∧
        EitherReduces (M := D) (a.i.map (a.j w)) (a.i.map (a.j R)) A (a.i.map (a.j b))) :
    SteelInclusion C order g a (w := w) R Γ := by
  refine countable_steel_of_either_cofinal C order g hw wd rank carrier a real good
    (fun B => ∃ b, M.mem b Γ ∧ B = a.i.map (a.j b)) ?_ ?_
  · rintro B ⟨b, hb, rfl⟩
    have points (p : M.Domain) (hp : J p) : ∃ y, M.mem y p := by
      obtain ⟨_, _, _, _, stat⟩ := ((carrier p).mp (g.proper p hp).1).1
      exact stat.2.2.1
    have hit := (ft_image_member_l Z order g points (a.image b) (a.image Γ)).mpr hb
    exact a.i.mem.mpr hit
  · intro A sub ub
    obtain ⟨b, hb, red⟩ := cofinal A sub ub
    exact ⟨a.i.map (a.j b), ⟨b, hb, rfl⟩, red⟩

end Countable

/-- Direct entry point from `GroundCofinalEither` to `WFSteel`. -/
theorem steel_of_ground_cofinal_either (h : GroundCofinalEither.{u}) : WFSteel.{u} :=
  steel_of_ground_cofinal (ground_cofinal_of_either h)

/-- Transitive two-step criterion: if every UB set `A` in `D` reduces (pos/flip)
to some `B` which in turn reduces (pos/flip) to some `i(j(b))` with `b ∈ Γ`,
then `GroundCofinal` holds. -/
theorem ground_cofinal_of_two_step
    (h : ∀ (c : Context.{u}), WellFounded c.M.mem → ∀ (s : Window c)
      (a : CountablePresentation c.C s.order s.generic) (R Γ : c.M.Domain),
      Baire_d (pairs c.C) c.w R → TopGamma (M := c.M) c.w R Γ →
      let D := extension_l c.M (ZFC.models_zf_l c.C) s.P s.U s.P s.J
      ∀ A, D.MemberSubset A (a.i.map (a.j R)) →
        UniversalBaire (M := D) (a.i.map (a.j c.w)) (a.i.map (a.j R)) A →
        ∃ B, EitherReduces (M := D) (a.i.map (a.j c.w)) (a.i.map (a.j R)) A B ∧
          ∃ b, c.M.mem b Γ ∧
            EitherReduces (M := D) (a.i.map (a.j c.w)) (a.i.map (a.j R)) B (a.i.map (a.j b))) :
    GroundCofinal.{u} := by
  refine ground_cofinal_of_either ?_
  intro c wf s a R Γ real good D A sub ub
  obtain ⟨B, r₁, b, hb, r₂⟩ := h c wf s a R Γ real good A sub ub
  have ZD := preserves_zf_l (ct_order_l (ZFC.models_zf_l c.C) s.carrier s.order)
    (ZFC.models_zf_l c.C) s.generic
  have big := countable_reals c.C s.order s.generic c.omega c.woodin s.rank s.carrier a real
  exact ⟨b, hb, either_reduces_trans ZD big r₁ r₂⟩

/-- Unconditional factoring: `SteelInclusion` plus Wadge-cofinality of `j '' Γ`
inside `i(j(Γ))` yields the `GroundCofinal` conclusion for that presentation. -/
theorem ground_cofinal_of_steel_and_image_cofinal {M : Structure.{u}} (C : M.Models ZFC)
    {w P U : M.Domain} {J : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P U P J)
    (a : CountablePresentation C order g)
    {R Γ : M.Domain}
    (steel : SteelInclusion C order g a (w := w) R Γ)
    (cof : ∀ B, (extension_l M (ZFC.models_zf_l C) P U P J).mem B (a.i.map (a.j Γ)) →
      ∃ b, M.mem b Γ ∧
        EitherReduces (M := extension_l M (ZFC.models_zf_l C) P U P J)
          (a.i.map (a.j w)) (a.i.map (a.j R)) B (a.i.map (a.j b))) :
    let D := extension_l M (ZFC.models_zf_l C) P U P J
    ∀ A, D.MemberSubset A (a.i.map (a.j R)) →
      UniversalBaire (M := D) (a.i.map (a.j w)) (a.i.map (a.j R)) A →
      ∃ b, M.mem b Γ ∧
        EitherReduces (M := D) (a.i.map (a.j w)) (a.i.map (a.j R)) A (a.i.map (a.j b)) := by
  intro D A sub ub
  exact cof A (steel A sub ub)

/-- Exact characterization of the per-presentation `GroundCofinal` obligation
assuming forward `TopPhi` in `D` (from `countable_forward` / `CountableMaximality`). -/
theorem ground_cofinal_iff_steel_and_image_cofinal {M : Structure.{u}} (C : M.Models ZFC)
    {w δ V P U : M.Domain} {J : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P U P J)
    (hw : M.IsOmega w) (wd : Woodin_d (pairs C) δ) (rank : V_d (pairs C) δ V)
    (carrier : Ct_carrier_d (pairs C) w V P) (a : CountablePresentation C order g)
    {R Γ : M.Domain} (real : Baire_d (pairs C) w R) (good : TopGamma (M := M) w R Γ)
    (forward : TopPhi (M := extension_l M (ZFC.models_zf_l C) P U P J)
      (a.i.map (a.j w)) (a.i.map (a.j R)) (a.i.map (a.j Γ))) :
    let D := extension_l M (ZFC.models_zf_l C) P U P J
    (∀ A, D.MemberSubset A (a.i.map (a.j R)) →
      UniversalBaire (M := D) (a.i.map (a.j w)) (a.i.map (a.j R)) A →
      ∃ b, M.mem b Γ ∧
        EitherReduces (M := D) (a.i.map (a.j w)) (a.i.map (a.j R)) A (a.i.map (a.j b)))
    ↔
    (SteelInclusion C order g a (w := w) R Γ ∧
     ∀ B, D.mem B (a.i.map (a.j Γ)) →
       ∃ b, M.mem b Γ ∧
         EitherReduces (M := D) (a.i.map (a.j w)) (a.i.map (a.j R)) B (a.i.map (a.j b))) := by
  intro D
  constructor
  · intro cof
    refine ⟨countable_steel_of_ground_either C order g hw wd rank carrier a real good cof, ?_⟩
    intro B hB
    obtain ⟨sub, ub⟩ := forward B hB
    exact cof B sub ub
  · rintro ⟨steel, cof⟩
    exact ground_cofinal_of_steel_and_image_cofinal C order g a steel cof

#print axioms UltimateL.Sealing.Reduction.either_reduces_trans
#print axioms UltimateL.Sealing.countable_wadge_flip
#print axioms UltimateL.Sealing.countable_wadge_either
#print axioms UltimateL.Sealing.countable_steel_of_either_cofinal
#print axioms UltimateL.Sealing.countable_steel_of_ground_either
#print axioms UltimateL.Sealing.steel_of_ground_cofinal_either
#print axioms UltimateL.Sealing.ground_cofinal_of_two_step
#print axioms UltimateL.Sealing.ground_cofinal_of_steel_and_image_cofinal
#print axioms UltimateL.Sealing.ground_cofinal_iff_steel_and_image_cofinal
end UltimateL.Sealing
