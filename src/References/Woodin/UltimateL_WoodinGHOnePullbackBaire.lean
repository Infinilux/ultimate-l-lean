import UltimateL_WoodinGHMinimumOfClosure

/-! Only one ambient Baire test is needed after constructing the
Martin–Monk head color. It is the characteristic-map pullback from the
ground's own Cantor space. There is no demand for arbitrary spaces or
continuous maps, and no identification with an ordinary-collapse
extension. AD remains a separate, explicit premise. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Category
universe u
variable {M : Structure.{u}}

def GhBaireOnePullback (w R d e A : M.Domain) : Prop :=
  ∃ X T f F, CantorSpace M w X T ∧ Continuous (M := M) w R X T f ∧
    (∀ x r, Rd_entry_d (M := M) x r f → Char (M := M) w d e x r) ∧
    BaireCertificate (M := M) w R A X T f F

/-- This is ordinary relative regularity only on the fixed binary
characteristic map. It is materially less than universal Baireness;
there is no quantification over other topological test spaces. -/
def GhGroundOnePullbackBaire : Prop :=
  ∀ (V : Structure.{0}) (C : V.Models ZFC), (∃ f : Nat → V.Domain, Function.Surjective f) →
    Wd_proper_d (pairs C) →
    ∀ {w R B S}, Baire_d (pairs C) w R → V.MemberSubset B R →
      UniversalBaire (M := V) w R B → Seed (M := V) B R S →
      ∀ A, V.MemberSubset A R → La_d S A → ∀ d e, V.mem d w → V.mem e w → d ≠ e →
        GhBaireOnePullback w R d e A

theorem gh_one_pullback_baire_of_ub (C : M.Models ZFC) {w R d e A : M.Domain}
    (real : Baire_d (pairs C) w R) (hd : M.mem d w) (he : M.mem e w)
    (ub : UniversalBaire (M := M) w R A) : GhBaireOnePullback w R d e A := by
  let Z := ZFC.models_zf_l C
  obtain ⟨X,T,space⟩ := space_exists Z real.1
  obtain ⟨f,cont,char⟩ := char_map Z space real hd he
  obtain ⟨F,hF⟩ := ub X T f (topology Z space) cont
  exact ⟨X,T,f,F,space,cont,char,hF⟩

theorem gh_ground_one_pullback_baire_of_ub_closure (closed : Remark44.UBClosure) :
    GhGroundOnePullbackBaire := by
  intro V C count pc w R B S real sub ub seed A aR aL d e dw ew _
  obtain ⟨Γ,good⟩ := topGamma_exists (ZFC.models_zf_l C) w R
  exact gh_one_pullback_baire_of_ub C real dw ew
    ((good A).mp (closed V C count pc real good ((good B).mpr ⟨sub,ub⟩) seed A aR aL)).2

/-- A single-characteristic certificate, even on just this one Cantor
space, is already incompatible with the actual native color. -/
theorem gh_native_color_no_pullback_baire (C : M.Models ZFC) {w R d e A : M.Domain}
    (ne : d ≠ e) (color : GhNativeBitColor (M := M) w R d A) :
    ¬ GhBaireOnePullback w R d e A := by
  rintro ⟨X,T,f,F,space,cont,char,dense,U,hu,law⟩
  obtain ⟨n,hn,x,y,hx,hy,flip,rx,ry,same⟩ := gh_same_open_single_flip C space dense hu
  obtain ⟨r,rR,xr⟩ := cont.1.2.1 x hx
  obtain ⟨s,sR,ys⟩ := cont.1.2.1 y hy
  have a := char x r xr
  have b := char y s ys
  have stay i (iw : M.mem i w) (dif : i ≠ n) :
      Rd_entry_d (M := M) i d r ↔ Rd_entry_d (M := M) i d s := by
    rw [a.digit ne iw,b.digit ne iw]
    simpa [dif, Classical.not_not] using (flip i iw).symm
  have split : Rd_entry_d (M := M) n d r ↔ ¬ Rd_entry_d (M := M) n d s := by
    rw [a.digit ne hn,b.digit ne hn]
    exact ((not_congr (flip n hn)).trans (by simp [Classical.not_not])).symm
  have diff := color n hn r s rR sR stay split
  have agree {t v} (ht : M.mem t X) (hv : M.mem v R) (tv : Rd_entry_d t v f)
      (rt : ResidualPoint (M := M) w T F t) : M.mem t U ↔ M.mem v A := by
    refine (law t ht rt).trans ⟨?_,fun h => ⟨v,hv,tv,h⟩⟩
    rintro ⟨v',hv',tv',good⟩
    exact cont.1.2.2 t ht v' hv' v hv tv' tv ▸ good
  exact iff_not_self (((agree hy sR ys ry).symm.trans (same.symm.trans (agree hx rR xr rx))).trans diff)

/-- Every bit switch on the common reals/naturals transfers to the
ground. No Baire truth or extra topology is transported here. -/
theorem gh_native_bit_color_image {N V : Structure.{0}} (Z : N.Models ZF) (C : V.Models ZFC)
    (i : FullMap N V) {w R d A : N.Domain}
    (color : GhNativeBitColor (M := N) w R d A) :
    GhNativeBitColor (M := V) (i.map w) (i.map R) (i.map d) (i.map A) := by
  let D := ZFC.models_zf_l C
  let K := ZF.modelsKP Z
  intro n nw r s rR sR preserve flip
  obtain ⟨k,kw,rfl⟩ := (i.full w n).mp nw
  obtain ⟨x,xR,rfl⟩ := (i.full R r).mp rR
  obtain ⟨y,yR,rfl⟩ := (i.full R s).mp sR
  have move u v : Rd_entry_d (M := N) u d v ↔ Rd_entry_d (M := V) (i.map u) (i.map d) (i.map v) :=
    image_entry_iff_l i.map i.inj i.full (KP.exists_pair K) D.1 u d v
  have stable j (jw : N.mem j w) (jk : j ≠ k) : Rd_entry_d (M := N) j d x ↔ Rd_entry_d (M := N) j d y :=
    (move j x).trans ((preserve (i.map j) (i.mem.mpr jw) (fun h => jk (i.inj h))).trans (move j y).symm)
  have split : Rd_entry_d (M := N) k d x ↔ ¬ Rd_entry_d (M := N) k d y :=
    (move k x).trans (flip.trans (not_congr (move k y).symm))
  exact i.mem.trans ((color k kw x y xR yR stable split).trans (not_congr i.mem.symm))

/-- Explicit AD and this one ambient Baire test suffice for no native
descent in the actual single-UB-generator model. This does not prove
the test or a full ambient regularity theorem. -/
theorem gh_relative_no_descent_of_ad_and_one_pullback (ad : WoodinAD)
    (regular : GhGroundOnePullbackBaire) : GhRelativeNoWadgeDescent := by
  intro V C count pc ω R B S real sub ub seed
  let D := ZFC.models_zf_l C
  let Z := la_model_zf_l S D seed.transitive
  let N := relativeModel D S
  let U := seed.real D
  let i : FullMap N V := ⟨Subtype.val,(la_inner_l D seed.transitive).inj,(la_inner_l D seed.transitive).full⟩
  change ∀ (w P : N.Domain), Baire_d (kp_pair_l (ZF.modelsKP Z)) w U →
    N.IsPowerSetOf P U → ∀ Q, ¬ InternalWadgeDescent Z w U P Q
  intro w P native _ Q chain
  have eq : ω = i.map w :=
    real.1.eq_l D.1 (image_omega_kp_l i.map i.inj i.full Z (ZF.modelsKP D) native.1)
  have full : Baire_d (pairs C) (i.map w) (i.map U) := eq ▸ real
  have cc := gh_choice_of_full_reals Z C i native full
  have AD := (ad_axiom_sat_l (ZF.modelsKP Z)).mp (ad V C count pc real sub ub seed)
  obtain ⟨d,_,dw⟩ := native.1.1.1
  obtain ⟨e,ed,ew⟩ := native.1.1.2 d dw
  have de : i.map d ≠ i.map e := fun h => KP.mem_irrefl_d (ZF.modelsKP Z) e (i.inj h ▸ ed.predecessor_mem)
  obtain ⟨Head,small,color⟩ := gh_actual_descent_color Z native AD cc chain (d := d)
  have test := regular V C count pc real sub ub seed Head.val
    ((image_subset_iff_l i.map i.inj i.full).mpr small) Head.property (i.map d) (i.map e)
    (eq.symm ▸ i.mem.mpr dw) (eq.symm ▸ i.mem.mpr ew) de
  exact gh_native_color_no_pullback_baire C de (gh_native_bit_color_image Z C i color) (eq ▸ test)

theorem gh_ub_minimum_of_ad_and_one_pullback (ad : WoodinAD) (regular : GhGroundOnePullbackBaire) :
    GhUBMinimum :=
  (gh_ub_minimum_iff_relative_no_wadge_descent ad).mpr
    (gh_relative_no_descent_of_ad_and_one_pullback ad regular)

#print axioms gh_native_color_no_pullback_baire
#print axioms gh_native_bit_color_image
#print axioms gh_relative_no_descent_of_ad_and_one_pullback
#print axioms gh_ub_minimum_of_ad_and_one_pullback
end UltimateL.Intro.RankMarker
