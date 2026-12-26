import UltimateL_WoodinSteelNativeHeightRead
import YesMetaZFC.SetTheory.Stationary.CountableRankHeight

/-! # Obtain an actual agreed ceiling from the raw cofinal tower

The cut comparison is not assumed to cover the requested ordinals.
Its exact upper height is calculated by the cofinal tower rank theorem.
Matching the ordinal predecessor rows then computes the canonical code
of j(m) and proves it accessible, even if the larger tower and the
forcing ambient have no global wellfoundedness. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Stationary LargeCardinal
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.Model.SmallGraph
open UltimateL.Sealing
universe u
variable {M N E : Structure.{u}}

private theorem codeMembers {x : M.Domain} (ax : Acc M.mem x) (v : SG_set.{u}) :
    v ∈ steelAccessibleCode ax ↔ ∃ y, ∃ hy : M.mem y x, steelAccessibleCode (ax.inv hy) = v := by
  let A := steelWFPart ax
  have eq := ground_map_full_l A (steel_wf_part_wellfounded ax) (⟨x,ax⟩ : A.Domain) v
  exact eq.trans ⟨fun ⟨y,hy,code⟩ => ⟨y.val,hy,code⟩,fun ⟨y,hy,code⟩ => ⟨⟨y,ax.inv hy⟩,hy,code⟩⟩

/-- Grounded bisimulation gives actual, not just extensional-theory,
agreement. Only the single right-hand root is known accessible. -/
theorem steel_code_from_pointed_relation (P : M.Domain → N.Domain → Prop)
    (forth : ∀ {x y}, P x y → ∀ x', M.mem x' x → ∃ y', N.mem y' y ∧ P x' y')
    (back : ∀ {x y}, P x y → ∀ y', N.mem y' y → ∃ x', M.mem x' x ∧ P x' y')
    {y : N.Domain} (ay : Acc N.mem y) {x : M.Domain} (h : P x y) : SteelCodeMatch x y := by
  induction ay generalizing x with
  | intro y children ih =>
    let ay := Acc.intro y children
    have paired (x' : M.Domain) (hx : M.mem x' x) :
        ∃ y', ∃ hy : N.mem y' y, SteelCodeMatch x' y' := by
      obtain ⟨y',hy,rel⟩ := forth h x' hx
      exact ⟨y',hy,ih y' hy rel⟩
    have ax : Acc M.mem x := .intro x (fun x' hx => (paired x' hx).elim fun _ t =>
      t.elim fun _ q => q.choose)
    refine ⟨ax,ay,SG_set.ext (fun v => ?_)⟩
    rw [codeMembers ax,codeMembers ay]
    constructor
    · rintro ⟨x',hx,rfl⟩
      obtain ⟨y',hy,_,_,eq⟩ := paired x' hx
      exact ⟨y',hy,eq.symm⟩
    · rintro ⟨y',hy,rfl⟩
      obtain ⟨x',hx,rel⟩ := back h y' hy
      obtain ⟨_,_,eq⟩ := ih y' hy rel
      exact ⟨x',hx,eq⟩

section Tower
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
variable (h : Cr_context_d C ω m W P R a U K η L ρ G)
local_alias "T" => cr_structure_l C h
local_alias "TZ" => ZFC.models_zf_l (cr_models_zfc_l C h)

/-- For this actual cofinal raw tower, *one* native ordinal j(m) is an
accessible ceiling agreeing with the ground measurable m, covering all
ground demands below m. No assumption about Acc of j(m) or any a priori
identification of ordinal rows occurs. -/
theorem steel_raw_tower_reaches_measurable (ZE : E.Models ZF) (e : FullMap M E)
    (meas : Measurable_d I m) (good : Acc M.mem m)
    {A q C₀ S V f C₁ S₁ j D F : E.Domain}
    (quot : Fe_quotient_d Z (G:=G) e.map W A q C₀ S) (iso : Wc_iso_d C₀ S V f)
    (lo : Wc_iso_d C₁ S₁ D F) (map : E.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP ZE)) j C₁ C₀)
    {b : T.Domain} (ib : Cr_image_d C h W b) (rel : Cr_rank_iso_d C h e.map q j F D b) :
    ∃ t : T.Domain, Cr_image_d C h m t ∧ T.IsOrdinal t ∧ SteelCodeMatch t m ∧ Acc T.mem b ∧
      ∀ β, M.mem β m → ∃ p, T.mem p t ∧ T.IsOrdinal p ∧ SteelCodeMatch p β := by
  obtain ⟨w,iw⟩ := cr_image_total_l C h ω
  obtain ⟨t,it⟩ := cr_image_total_l C h m
  have fj := measurable_fully_jonsson_l C h.omega meas
  obtain ⟨rank,tb,_,_⟩ := cr_rank_model_l C h iw it ib fj.2.1 fj.2.2.1 fj.2.2.2.1
  have ord := v_ordinal_l _ rank
  have height := cr_rank_height_l C h ZE e.map e.inj e.full meas quot iso lo map ib rel
  let J := kp_pair_l (ZF.modelsKP TZ)
  let P' (p : T.Domain) (v : M.Domain) : Prop := (p=t ∧ v=m) ∨
    (T.mem p t ∧ M.mem v m ∧ Cr_rank_copy_d C h e.map q j F p (e.map v))
  have lower {p : T.Domain} (pt : T.mem p t) :
      ∃ v, M.mem v m ∧ Cr_rank_copy_d C h e.map q j F p (e.map v) := by
    obtain ⟨y,hpy⟩ := (rel.left p).mp (ZF.v_ordinal_mem_l J TZ rank pt)
    have yD := (rel.right y).mpr ⟨p,hpy⟩
    have oy := (rel.ordinal_l C h (ZF.modelsKP ZE) tb lo.transitive hpy).mp (ord.mem pt)
    obtain ⟨v,vm,eq⟩ := (e.full m y).mp ((height y).mp ⟨yD,oy⟩)
    exact ⟨v,vm,eq.symm ▸ hpy⟩
  have upper {v : M.Domain} (vm : M.mem v m) :
      ∃ p, T.mem p t ∧ Cr_rank_copy_d C h e.map q j F p (e.map v) := by
    obtain ⟨evD,oe⟩ := (height _).mpr (e.mem.mpr vm)
    obtain ⟨p,hp⟩ := (rel.right _).mp evD
    have op := (rel.ordinal_l C h (ZF.modelsKP ZE) tb lo.transitive hp).mpr oe
    exact ⟨p,ZF.v_ordinal_height_l TZ rank op ((rel.left p).mpr ⟨_,hp⟩),hp⟩
  have both : SteelCodeMatch t m := by
    apply steel_code_from_pointed_relation P' (y:=m) (x:=t) ?_ ?_ good (.inl ⟨rfl,rfl⟩)
    · intro p v pair x xp
      rcases pair with ⟨rfl,rfl⟩ | ⟨pt,_,pv⟩
      · obtain ⟨r,rm,xr⟩ := lower xp
        exact ⟨r,rm,.inr ⟨xp,rm,xr⟩⟩
      · have xt := ord.transitive _ pt _ xp
        obtain ⟨r,rm,xr⟩ := lower xt
        exact ⟨r,e.mem.mp ((rel.compare _ _ _ _ xr pv).2.mp xp),.inr ⟨xt,rm,xr⟩⟩
    · intro p v pair r rv
      rcases pair with ⟨rfl,rfl⟩ | ⟨_,vm,pv⟩
      · obtain ⟨x,xt,xr⟩ := upper rv
        exact ⟨x,xt,.inr ⟨xt,rv,xr⟩⟩
      · have rm := meas.1.1.transitive _ vm _ rv
        obtain ⟨x,xt,xr⟩ := upper rm
        exact ⟨x,(rel.compare _ _ _ _ xr pv).2.mpr (e.mem.mpr rv),.inr ⟨xt,rm,xr⟩⟩
  have idFull (c x : T.Domain) : T.mem x (id c) ↔ ∃ y, T.mem y c ∧ id y = x :=
    ⟨fun h => ⟨x,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩
  refine ⟨t,it,ord,both,image_rank_acc_l TZ id idFull both.choose rank,fun β βm => ?_⟩
  obtain ⟨p,pt,same⟩ := steel_code_match_member both βm
  exact ⟨p,pt,ord.mem pt,same⟩
end Tower
#print axioms steel_code_from_pointed_relation
#print axioms steel_raw_tower_reaches_measurable
end UltimateL.Intro.WeakCollapse
