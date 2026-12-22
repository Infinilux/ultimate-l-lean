import UltimateL_SteelCofinal

/-!
# Helper lemmas for `GroundCofinal` and continuous reductions

All declarations are `sorry`-free and written against the repository's Lean 4.36.0
APIs (`UltimateL_SteelContinuous.lean`, `UltimateL_SteelWadge.lean`,
`UltimateL_SteelCofinal.lean`, `UltimateL_Intro_Baire.lean`,
`UltimateL_SteelHomogeneous.lean`).
-/

namespace UltimateL.Sealing.Reduction
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro UltimateL.Intro.Wadge
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w R A A' B B' h₁ h₂ : M.Domain}

/-- Identity map on a Baire space `R` is a continuous reduction map. -/
theorem map_id_of_baire (real : Baire_d I w R) :
    ∃ h, Map (M := M) w R h ∧
      ∀ x, M.mem x R → ∀ y, M.mem y R → (Rd_entry_d (M := M) x y h ↔ y = x) := by
  obtainₛ h, fh, law := ⟪x ∈ R ↦ y ∈ R | y ∈ R ∧ y = x⟫ using I
  refine ⟨h, ⟨fn0_of_function_l (ZF.modelsKP Z) fh, ?_⟩, ?_⟩
  · intro x hx y hy xy i hi
    have hyx : y = x := ((law x y).mp xy).2.2
    subst hyx
    obtain ⟨n, sn, hn⟩ := real.1.1.2 i hi
    refine ⟨n, hn, ?_⟩
    intro u hu v hv uv near j ij
    have hvu : v = u := ((law u v).mp uv).2.2
    subst hvu
    exact near i sn.predecessor_mem j ij
  · intro x hx y hy
    exact (law x y).trans ((and_iff_right hx).trans (and_iff_right hy))

theorem reduces_refl (real : Baire_d I w R) : Reduces (M := M) w R A A := by
  obtain ⟨h, mh, eq⟩ := map_id_of_baire Z real
  exact ⟨h, mh, fun x hx y hy xy => by rw [(eq x hx y hy).mp xy]⟩

theorem reduces_congr (red : Reduces (M := M) w R A B)
    (hA : ∀ x, M.mem x R → (M.mem x A ↔ M.mem x A'))
    (hB : ∀ y, M.mem y R → (M.mem y B ↔ M.mem y B')) :
    Reduces (M := M) w R A' B' := by
  obtain ⟨h, mh, law⟩ := red
  exact ⟨h, mh, fun x hx y hy xy => (hA x hx).symm.trans ((law x hx y hy xy).trans (hB y hy))⟩

/-- Uniform prefix modulus for a finite initial segment of output coordinates. -/
theorem prefix_modulus (real : Baire_d I w R) (map : Map (M := M) w R h₁)
    {x y} (hx : M.mem x R) (hy : M.mem y R) (xy : Rd_entry_d (M := M) x y h₁) :
    ∀ m, M.mem m w → ∃ n, M.mem n w ∧
      ∀ u, M.mem u R → ∀ v, M.mem v R → Rd_entry_d (M := M) u v h₁ →
        Initial (M := M) n x u → Initial (M := M) m y v := by
  apply real.1.induction (fun m => ∃ n, M.mem n w ∧
    ∀ u, M.mem u R → ∀ v, M.mem v R → Rd_entry_d (M := M) u v h₁ →
      Initial (M := M) n x u → Initial (M := M) m y v)
  · obtainₛ D, hd := ⟪m ∈ w | ∃ n ∈ w, ∀ u ∈ R, ∀ v ∈ R, rd_entry0_sat_l(u,v,h₁) →
      Initial(n,x,u) → Initial(m,y,v)⟫
    exact ⟨D, hd⟩
  · intro e empty
    obtain ⟨z, _, hz⟩ := real.1.1.1
    exact ⟨z, hz, fun _ _ _ _ _ _ k hk => (empty k hk).elim⟩
  · intro m hm ih k mk
    obtain ⟨n₁, hn₁, law₁⟩ := ih
    obtain ⟨n₂, hn₂, law₂⟩ := map.2 x hx y hy xy m hm
    have ow : M.IsOrdinal w := real.1.isOrdinal (ZF.modelsKP Z)
    have on₁ : M.IsOrdinal n₁ := ow.mem hn₁
    have on₂ : M.IsOrdinal n₂ := ow.mem hn₂
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) on₁ on₂ with eq | lt | gt
    · refine ⟨n₂, hn₂, fun u hu v hv uv near j hj => ?_⟩
      rcases (mk j).mp hj with jlt | jeq
      · exact law₁ u hu v hv uv (fun r hr => near r (eq ▸ hr)) j jlt
      · obtain rfl := Z.1.eq_of_same_members j m jeq
        exact law₂ u hu v hv uv near
    · refine ⟨n₂, hn₂, fun u hu v hv uv near j hj => ?_⟩
      rcases (mk j).mp hj with jlt | jeq
      · exact law₁ u hu v hv uv (fun r hr => near r (on₂.transitive n₁ lt r hr)) j jlt
      · obtain rfl := Z.1.eq_of_same_members j m jeq
        exact law₂ u hu v hv uv near
    · refine ⟨n₁, hn₁, fun u hu v hv uv near j hj => ?_⟩
      rcases (mk j).mp hj with jlt | jeq
      · exact law₁ u hu v hv uv near j jlt
      · obtain rfl := Z.1.eq_of_same_members j m jeq
        exact law₂ u hu v hv uv (fun r hr => near r (on₁.transitive n₂ gt r hr))

theorem reduces_trans (real : Baire_d I w R)
    (r₁ : Reduces (M := M) w R A B) (r₂ : Reduces (M := M) w R B B') :
    Reduces (M := M) w R A B' := by
  obtain ⟨h₁, mh₁, l₁⟩ := r₁
  obtain ⟨h₂, mh₂, l₂⟩ := r₂
  obtain ⟨h, hc⟩ := cp0_exists_l (ZF.modelsKP Z) mh₁.1 mh₂.1
  have split {x z} (hx : M.mem x R) (xz : Rd_entry_d (M := M) x z h) :
      ∃ y, M.mem y R ∧ Rd_entry_d (M := M) x y h₁ ∧ Rd_entry_d (M := M) y z h₂ := by
    obtain ⟨y, hy, z', _, xy, yz', xz'⟩ := hc.2 x hx
    have hz_eq : z' = z := hc.1.2.2 x hx z' (hc.1.bound_l xz').2 z (hc.1.bound_l xz).2 xz' xz
    subst hz_eq
    exact ⟨y, hy, xy, yz'⟩
  refine ⟨h, ⟨hc.1, ?_⟩, ?_⟩
  · intro x hx z hz xz i hi
    obtain ⟨y, hy, xy, yz⟩ := split hx xz
    obtain ⟨m, hm, d₂⟩ := mh₂.2 y hy z hz yz i hi
    obtain ⟨n, hn, d₁⟩ := prefix_modulus Z real mh₁ hx hy xy m hm
    refine ⟨n, hn, fun u hu v hv uv near => ?_⟩
    obtain ⟨t, ht, ut, tv⟩ := split hu uv
    exact d₂ t ht v hv tv (d₁ u hu t ht ut near)
  · intro x hx z hz xz
    obtain ⟨y, hy, xy, yz⟩ := split hx xz
    exact (l₁ x hx y hy xy).trans (l₂ y hy z hz yz)

/-- Negative (flip) Wadge reduction: `x ∈ A ↔ h(x) ∉ B`. -/
def FlipReduces (w R A B : M.Domain) : Prop :=
  ∃ h, Map (M := M) w R h ∧ ∀ x, M.mem x R → ∀ y, M.mem y R →
    Rd_entry_d (M := M) x y h → (M.mem x A ↔ ¬ M.mem y B)

theorem reduces_of_flip_compl {B' : M.Domain}
    (red : FlipReduces (M := M) w R A B)
    (compl : ∀ y, M.mem y R → (M.mem y B' ↔ ¬ M.mem y B)) :
    Reduces (M := M) w R A B' := by
  obtain ⟨h, mh, law⟩ := red
  exact ⟨h, mh, fun x hx y hy xy => (law x hx y hy xy).trans (compl y hy).symm⟩

end UltimateL.Sealing.Reduction

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Maximality
open Reduction
universe u

variable {M : Structure.{u}}
set_predicate ComplIn / complIn_m (R b b') in M :=
  ⟪∀ y ∈ R, y ∈ b' ↔ y ∉ b⟫

/-- Topological universal Baireness is closed under complement inside `R`. -/
theorem ub_compl {M : Structure.{u}} (Z : M.Models ZF) {w R b b' : M.Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R)
    (ub : UniversalBaire (M := M) w R b)
    (comp : ComplIn (M := M) R b b') :
    UniversalBaire (M := M) w R b' := by
  let I := kp_pair_l (ZF.modelsKP Z)
  intro X T f top cont
  obtain ⟨F, denseF, U, hU, law⟩ := ub X T f top cont
  obtainₛ S, hS := ⟪W ∈ T | ∀ x ∈ W, x ∉ U⟫
  obtain ⟨V, hV, opV⟩ := top.2 S (fun W hW => ((hS W).mp hW).1)
  have disUV : ∀ x, M.mem x X → M.mem x U → ¬ M.mem x V := by
    intro x hx xu xv
    obtain ⟨W, hW, xw⟩ := (opV x hx).mp xv
    exact ((hS W).mp hW).2 x xw xu
  obtainₛ P₂, hP₂ := ⟪W ∈ T | W = U ∨ W = V⟫
  obtain ⟨D₀, hD₀, opD₀⟩ := top.2 P₂ (fun W hW => ((hP₂ W).mp hW).1)
  have memD₀ x (hx : M.mem x X) : M.mem x D₀ ↔ M.mem x U ∨ M.mem x V := by
    refine (opD₀ x hx).trans ⟨?_, ?_⟩
    · rintro ⟨W, hW, xw⟩
      rcases ((hP₂ W).mp hW).2 with rfl | rfl
      · exact .inl xw
      · exact .inr xw
    · rintro (xu | xv)
      · exact ⟨U, (hP₂ U).mpr ⟨hU, .inl rfl⟩, xu⟩
      · exact ⟨V, (hP₂ V).mpr ⟨hV, .inr rfl⟩, xv⟩
  have denseD₀ : Dense (M := M) T D₀ := by
    intro W hW x hx
    by_cases hit : ∃ y, M.mem y W ∧ M.mem y U
    · obtain ⟨y, yw, yu⟩ := hit
      have yx := top.1.2.1 W hW y yw
      exact ⟨y, yw, (memD₀ y yx).mpr (.inl yu)⟩
    · have wS : M.mem W S := (hS W).mpr ⟨hW, fun y yw yu => hit ⟨y, yw, yu⟩⟩
      have xx := top.1.2.1 W hW x hx
      exact ⟨x, hx, (memD₀ x xx).mpr (.inr ((opV x xx).mpr ⟨W, wS, hx⟩))⟩
  have fF := fn0_function_l (ZF.modelsKP Z) denseF.1
  obtainₛ F', fF', lawF' := ⟪i ∈ w ↦ E ∈ T | E ∈ T ∧ ∃ D ∈ T,
    rd_entry0_sat_l(i, D, F) ∧ ∀ x ∈ X, x ∈ E ↔ x ∈ D₀ ∧ x ∈ D⟫ using I
  case total =>
    intro i hi
    obtain ⟨D, hD, iD⟩ := fF.2.2 i hi
    obtain ⟨E, hE, inter⟩ := top.1.2.2 D₀ hD₀ D hD
    exact ⟨E, hE, D, hD, iD, inter⟩
  case unique =>
    rintro i _ E₁ E₂ ⟨hE₁, D₁, hD₁, iD₁, int₁⟩ ⟨hE₂, D₂, hD₂, iD₂, int₂⟩
    obtain rfl := fF.1.2 i D₁ D₂ iD₁ iD₂
    apply Z.1.eq_of_same_members
    intro x
    constructor
    · intro h1
      have hx := top.1.2.1 E₁ hE₁ x h1
      exact (int₂ x hx).mpr ((int₁ x hx).mp h1)
    · intro h2
      have hx := top.1.2.1 E₂ hE₂ x h2
      exact (int₁ x hx).mpr ((int₂ x hx).mp h2)
  refine ⟨F', ⟨fn0_of_function_l (ZF.modelsKP Z) fF', ?_⟩, V, hV, ?_⟩
  · intro i hi E hE iE W hW x hx
    obtain ⟨_, _, D, hD, iD, inter⟩ := (lawF' i E).mp iE
    have dD : Dense (M := M) T D := denseF.2 i hi D hD iD
    obtain ⟨G, hG, intWG⟩ := top.1.2.2 W hW D hD
    obtain ⟨y, yw, yd⟩ := dD W hW x hx
    have yx := top.1.2.1 W hW y yw
    obtain ⟨z, zg, zd₀⟩ := denseD₀ G hG y ((intWG y yx).mpr ⟨yw, yd⟩)
    have zx := top.1.2.1 G hG z zg
    obtain ⟨zw, zd⟩ := (intWG z zx).mp zg
    exact ⟨z, zw, (inter z zx).mpr ⟨zd₀, zd⟩⟩
  · intro x hx res'
    have resF : ResidualPoint (M := M) w T F x := by
      intro i hi D hD iD
      obtain ⟨E, hE, iE⟩ := fF'.2.2 i hi
      obtain ⟨_, _, D', _, iD', inter⟩ := (lawF' i E).mp iE
      obtain rfl := fF.1.2 i D D' iD iD'
      exact ((inter x hx).mp (res' i hi E hE iE)).2
    have xD₀ : M.mem x D₀ := by
      obtain ⟨i₀, _, hi₀⟩ := real.1.1.1
      obtain ⟨E, hE, iE⟩ := fF'.2.2 i₀ hi₀
      obtain ⟨_, _, _, _, _, inter⟩ := (lawF' i₀ E).mp iE
      exact ((inter x hx).mp (res' i₀ hi₀ E hE iE)).1
    have xv_iff : M.mem x V ↔ ¬ M.mem x U :=
      ⟨fun xv xu => disUV x hx xu xv,
       fun nu => ((memD₀ x hx).mp xD₀).resolve_left nu⟩
    refine xv_iff.trans ((not_congr (law x hx resF)).trans ?_)
    constructor
    · intro no
      obtain ⟨r, hr, xr⟩ := cont.1.2.1 x hx
      refine ⟨r, hr, xr, (comp r hr).mpr (fun rb => no ⟨r, hr, xr, rb⟩)⟩
    · rintro ⟨r, hr, xr, rb'⟩ ⟨r', hr', xr', r'b⟩
      obtain rfl := cont.1.2.2 x hx r hr r' hr' xr xr'
      exact (comp r hr).mp rb' r'b

/-- Complement closure inside `Γ` follows directly from `TopGamma` + `ub_compl`. -/
theorem ground_compl {M : Structure.{u}} (Z : M.Models ZF) {w R Γ b : M.Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R)
    (good : TopGamma (M := M) w R Γ) (hb : M.mem b Γ) :
    ∃ b', M.mem b' Γ ∧ ComplIn (M := M) R b b' := by
  obtain ⟨_, ub⟩ := (good b).mp hb
  obtainₛ b', hb' := ⟪y ∈ R | y ∉ b⟫
  have sub' : M.MemberSubset b' R := fun y hy => ((hb' y).mp hy).1
  have comp : ComplIn (M := M) R b b' := fun y hy => (hb' y).trans (and_iff_right hy)
  exact ⟨b', (good b').mpr ⟨sub', ub_compl Z real ub comp⟩, comp⟩

/-- Either positive or flip reduction to some ground UB set `i(j(b))` suffices
for `GroundCofinal`. -/
def GroundCofinalEither : Prop :=
  ∀ (c : Context.{u}), WellFounded c.M.mem → ∀ (s : Window c)
    (a : CountablePresentation c.C s.order s.generic) (R Γ : c.M.Domain),
    Baire_d (pairs c.C) c.w R → TopGamma (M := c.M) c.w R Γ →
    let D := extension_l c.M (ZFC.models_zf_l c.C) s.P s.U s.P s.J
    ∀ A, D.MemberSubset A (a.i.map (a.j R)) →
      UniversalBaire (M := D) (a.i.map (a.j c.w)) (a.i.map (a.j R)) A →
        ∃ b, c.M.mem b Γ ∧
          (Reduces (M := D) (a.i.map (a.j c.w)) (a.i.map (a.j R)) A (a.i.map (a.j b)) ∨
           FlipReduces (M := D) (a.i.map (a.j c.w)) (a.i.map (a.j R)) A (a.i.map (a.j b)))

/-- Reduction of `GroundCofinal` to `GroundCofinalEither`. -/
theorem ground_cofinal_of_either (h : GroundCofinalEither.{u}) : GroundCofinal.{u} := by
  intro c wf s a R Γ real good D A sub ub
  obtain ⟨b, hb, pos | flip⟩ := h c wf s a R Γ real good A sub ub
  · exact ⟨b, hb, pos⟩
  · let Z := ZFC.models_zf_l c.C
    obtain ⟨b', hb', comp⟩ := ground_compl Z real good hb
    have el : Elementary a.j :=
      countable_elementary c.C s.order s.generic c.omega s.rank s.carrier a
    let ρ : Env c.M 3 := ⟨fun n => [R, b, b'].get n, fun _ => R⟩
    have compN : ComplIn (a.j R) (a.j b) (a.j b') :=
      (complIn_sat_l (image_env_l a.j ρ) (.bound 0) (.bound 1) (.bound 2)).mp
        ((el _ (complIn_m_freeClosed _ _ _ rfl rfl rfl) ρ).mp
          ((complIn_sat_l ρ (.bound 0) (.bound 1) (.bound 2)).mpr comp))
    refine ⟨b', hb', reduces_of_flip_compl flip ?_⟩
    intro y hy
    obtain ⟨y', hy', rfl⟩ := (a.i.full (a.j R) y).mp hy
    exact a.i.mem.trans ((compN y' hy').trans (not_congr a.i.mem.symm))

end UltimateL.Sealing
