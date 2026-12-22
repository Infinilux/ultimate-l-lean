import UltimateL_WoodinNumberedSmallProbes
import UltimateL_PrelimChoose

/-! # Actual Hom* births from numbered positive trees
The positive tree is given in a genuine proper collapse stage. The
negative tree is constructed once, and its image uses the same ranks
through all small probes. Both full signs are identified with literal
unions of canonical interpretations. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Pmax Relative Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
variable (lev : Levy Z w δ K P U) (gen : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "CE" => preserves_zfc_l (Levy.poset Z lev) C gen
local_alias "ZE" => ZFC.models_zf_l CE
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (e : FullMap M E) (ground : ∀ a, Gval_d M P U P G a (e.map a))
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=δ) C e

private theorem numbered_projection_set {D : Structure.{u}} (W : D.Models ZF)
    {a Q F T : D.Domain} (ha : D.IsOmega a) :
    ∃ R X, Baire_d (kp_pair_l (ZF.modelsKP W)) a R ∧ D.MemberSubset X R ∧
       ∀ x, D.mem x X ↔ Tp_projection_d (kp_pair_l (ZF.modelsKP W)) a a Q F T x := by
  let J := kp_pair_l (ZF.modelsKP W)
  obtain ⟨R,br⟩ := baire_exists_l J W ha
  obtainₛ X, sep := ⟪x ∈ R | Tp_projection_d(a,a,Q,F,T,x)⟫ using J
  exact ⟨R,X,br,fun x hx => ((sep x).mp hx).1,fun x => (sep x).trans
    ⟨And.right,fun p => ⟨(br.2 x).mpr (p.elim fun _ h => h.2.2.1),p⟩⟩⟩

private theorem smaller_than_cardinal {D : Structure.{u}} (W : D.Models ZF)
    {X μ κ : D.Domain} (card : D.IsCardinal (kp_pair_l (ZF.modelsKP W)) κ)
    (hμ : D.mem μ κ) (hX : D.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP W)) X μ) :
      D.CardinalLess (kp_pair_l (ZF.modelsKP W)) X κ := by
  let J := kp_pair_l (ZF.modelsKP W)
  obtain ⟨f,fi⟩ := hX
  obtain ⟨i,ii⟩ := ZF.exists_inclusionInjection W J (card.1.transitive.memberSubset hμ)
  refine ⟨ZF.exists_compositionInjection W J fi ii,?_⟩
  intro eq
  obtain ⟨g,gi⟩ := eq.symm W J
  exact ZF.cardinal_not_le_member_l J W card hμ (ZF.exists_compositionInjection W J gi.1 fi)

include lev gen ground in
/-- An actual numbered tree at a proper stage has a canonical Wilson
birth as soon as one common checked rank cap is large enough. This
statement does not yet choose the cap. -/
theorem numbered_hom_star_of_preserved_cap
    (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    (hw : M.IsOmega w) (wd : M.mem w δ) (reg : M.IsRegularCardinal I δ)
    (sl : M.IsStrongLimitCardinal I δ) (s : Stage)
    {κ Ω Q F T h : s.model.Domain}
    (regₛ : s.model.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) κ)
    (above : s.model.mem (s.j.map δ) κ)
    (fullCap : E.IsUncountableCardinal J (e.map w) (s.i.map κ))
    (p : s.model.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) Q (s.j.map w) Ω)
    (fs : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) (s.j.map w) Q F)
    (tree : Tree_d F T)
    (number : s.model.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) h T (s.j.map w)) :
    ∃ A : E.Domain,
      (∀ x, E.mem x A ↔ Tp_projection_d J (e.map w) (e.map w) (s.i.map Q) (s.i.map F) (s.i.map T) x) ∧
      HomStarWitness (C:=C) (w:=w) (δ:=δ) (e:=e) A := by
  let D := s.model
  let W := ZFC.models_zf_l s.zfc
  let Jₛ := kp_pair_l (ZF.modelsKP W)
  have he := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) hw
  have hws := image_omega_kp_l s.j.map s.j.inj s.j.full Z (ZF.modelsKP W) hw
  have hdk : D.mem (s.j.map w) κ := regₛ.isCardinal.1.transitive _ above _ (s.j.mem.mpr wd)
  have ds : D.IsOrdinal (s.j.map δ) := regₛ.isCardinal.1.mem above
  obtain ⟨r,X,rb,xsub,rd⟩ := numbered_projection_set W (Q:=Q) (F:=F) (T:=T) hws
  obtain ⟨enum,onto⟩ := count
  have cnt := extension_countable_l (B:=s.P₀) (R:=s.R₀) (z:=s.P₀)
    (G:=fun p => M.mem p s.P₀ ∧ G p) Z enum onto
  obtain ⟨H,B,K',V,N,oH,pair,forces,outer⟩ :=
    fixed_numbered_pair_for_all_small_probes s.zfc cnt hws hdk regₛ rb p fs tree number (fun x _ => (rd x).symm)
  obtain ⟨H₀,oH₀,eqH⟩ := every_ordinal_old Z (Levy.poset Z s.low) s.gen s.j s.ground oH
  subst H
  obtain ⟨B₀,p₀⟩ := ZF.exists_cartesianProduct Z I w H₀
  obtain ⟨F₀,f₀⟩ := ZF.fseq_space_exists_l I Z hw B₀
  have ps := image_product_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W)) s.j.map s.j.inj s.j.full p₀
  have bEq := W.1.eq_of_same_members B (s.j.map B₀) (fun y => (pair.2.1 y).trans (ps y).symm)
  subst B
  have ff := image_fseq_l Z W s.j.map s.j.inj s.j.full hw hws f₀
  have fEq := W.1.eq_of_same_members K' (s.j.map F₀) (fun y => (pair.2.2.1 y).trans (ff y).symm)
  subst K'
  obtain ⟨_,A,_,_,readA⟩ := numbered_projection_set ZE (Q:=s.i.map Q) (F:=s.i.map F) (T:=s.i.map T) he
  have cap : E.IsUncountableCardinal J (s.i.map (s.j.map w)) (s.i.map κ) := by
    simpa only [s.square] using fullCap
  obtain ⟨pos,neg⟩ := outer E CE s.i
  have pp x := (show Tp_projection_d J (e.map w) (e.map w) (e.map B₀) (e.map F₀) (s.i.map V) x ↔ E.mem x A by
    simpa only [s.square] using ((pos x).trans (by simpa only [s.square] using (readA x).symm)))
  have nn x (fx : Fn0_d (e.map w) (e.map w) x) :
      Tp_projection_d J (e.map w) (e.map w) (e.map B₀) (e.map F₀) (s.i.map N) x ↔ ¬ E.mem x A := by
    have law := neg cap x (by simpa only [s.square] using fx)
    exact (by simpa only [s.square] using law : _ ↔
      ¬ Tp_projection_d J (e.map w) (e.map w) (e.map B₀) (e.map F₀) (s.i.map V) x).trans (not_congr (pp x))
  have all P U (small : D.CardinalLess Jₛ P (s.j.map δ)) (O : Cond_order_d D P U P) : QComplements (M:=D) P U (s.j.map w) (s.j.map B₀) (s.j.map F₀) V N := by
    obtain ⟨μ,lt,bound⟩ := ZF.ordinal_small_bound_l Jₛ W ds small
    exact forces P U (smaller_than_cardinal W regₛ.isCardinal
      (regₛ.isCardinal.1.transitive _ above _ lt) bound) O
  refine ⟨A,readA,s,s.j.map H₀,s.j.map B₀,s.j.map F₀,V,N,r,X,oH,xsub,pair,all,?_,?_⟩
  · intro x
    have pr (fx : Fn0_d (e.map w) (e.map w) x) :=
      (projection_union_iff lev gen ground s hw wd reg sl p₀ f₀ pair.2.2.2.1 fx).trans (pp x)
    constructor
    · intro xa
      have fx := fn0_of_function_l (ZF.modelsKP ZE) (((readA x).mp xa).elim fun _ h => h.2.2.1)
      exact (pr fx).mpr xa
    · intro xu
      obtain ⟨t,_,_,_,y,fy,eq,_⟩ := id xu
      have fx : Fn0_d (e.map w) (e.map w) x := eq ▸ t.square w ▸
        image_fn0_weak_l (ZF.modelsKP (ZFC.models_zf_l t.zfc)) ZE.1 t.i.map t.i.inj t.i.full fy
      exact (pr fx).mp xu
  · intro x fx
    exact ((projection_union_iff lev gen ground s hw wd reg sl p₀ f₀ pair.2.2.2.2.1 fx).trans (nn x fx)).symm

#print axioms numbered_hom_star_of_preserved_cap

include lev gen ground in
/-- Analytic numbered-tree fragment of the canonical Wilson class:
every positive tree whose nodes already have a natural-number numbering
at its actual proper stage has a full-collapse interpretation with
a literal Hom* birth. A sufficiently large common regular cap is
constructed rather than assuming δ itself survives the whole collapse. -/
theorem numbered_positive_has_hom_star_birth
    (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    (hw : M.IsOmega w) (wd : M.mem w δ) (reg : M.IsRegularCardinal I δ)
    (sl : M.IsStrongLimitCardinal I δ) (s : Stage)
    {Ω Q F T h : s.model.Domain}
    (p : s.model.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) Q (s.j.map w) Ω)
    (fs : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) (s.j.map w) Q F)
    (tree : Tree_d F T)
    (number : s.model.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) h T (s.j.map w)) :
    ∃ A : E.Domain,
      (∀ x, E.mem x A ↔ Tp_projection_d J (e.map w) (e.map w) (s.i.map Q) (s.i.map F) (s.i.map T) x) ∧
      HomStarWitness (C:=C) (w:=w) (δ:=δ) (e:=e) A := by
  obtain ⟨μ,cm,eqm⟩ := ZFC.cardinal_rep_l I C P
  obtain ⟨ν,cn,eqn⟩ := ZFC.cardinal_rep_l I C s.P₀
  let values : Fin 3 → M.Domain := fun i => [δ,μ,ν].get i
  obtain ⟨packet,_,inPack⟩ := ZF.finite_params_l I Z hw values
  obtain ⟨ρ,V,rank,hpack⟩ := ZF.v_cover_l I Z packet
  have elem i : M.mem (values i) V :=
    v_transitive_l I rank packet hpack _ ((inPack _).mpr ⟨i,rfl⟩)
  have dρ := ZF.v_ordinal_height_l Z rank reg.isCardinal.1 (elem 0)
  have mρ := ZF.v_ordinal_height_l Z rank cm.1 (elem 1)
  have nρ := ZF.v_ordinal_height_l Z rank cn.1 (elem 2)
  have oρ := v_ordinal_l I rank
  obtain ⟨κ₀,ρκ,rκ⟩ := UltimateL.Prelim.regular_above C hw oρ (oρ.transitive _ dρ _ wd)
  have dk := rκ.isCardinal.1.transitive _ ρκ _ dρ
  have wk := rκ.isCardinal.1.transitive _ dk _ wd
  have mk := rκ.isCardinal.1.transitive _ ρκ _ mρ
  have nk := rκ.isCardinal.1.transitive _ ρκ _ nρ
  obtain ⟨f,fi⟩ := eqm.symm Z I
  obtain ⟨g,gi⟩ := eqn.symm Z I
  have sm := smaller_than_cardinal Z rκ.isCardinal mk ⟨f,fi.1⟩
  have ss := smaller_than_cardinal Z rκ.isCardinal nk ⟨g,gi.1⟩
  have capE := checked_regular_of_small_probe C hw wk rκ (Levy.poset Z lev) sm gen e ground
  have capS := checked_regular_of_small_probe C hw wk rκ (Levy.poset Z s.low) ss s.gen s.j s.ground
  have card : E.IsUncountableCardinal J (e.map w) (s.i.map (s.j.map κ₀)) := by
    rw [s.square]
    exact ⟨capE.isCardinal,e.mem.mpr wk⟩
  exact numbered_hom_star_of_preserved_cap C lev gen e ground count hw wd reg sl s capS
    (s.j.mem.mpr dk) card p fs tree number

#print axioms numbered_positive_has_hom_star_birth
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
