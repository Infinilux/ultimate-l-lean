import UltimateL_WoodinGHWoodinWidePairPreimage
import UltimateL_WoodinGHWoodinWideLeafAbsolute
import YesMetaZFC.SetTheory.Pmax.Parameter.HCExternalImage

/-! An actual fixed-real section chosen in a full inner model has the
right literal interpretation even on all of the outer reals. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive Pmax LargeCardinal
open UltimateL.Sealing UltimateL.Intro.Remark44.Bounded
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

theorem gh_wide_pair_section_certificate {w S f g x c : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d I w w S)
    (_idx : Kc_index_d I w f g) (_xf : Fn0_d w w x)
    (code : GhWideCode Z w S c) :
    ∃ ν D E C d, M.IsOrdinal ν ∧ Fseq_space_d I w ν D ∧
      M.IsSetInjectionFromTo I E S ν ∧ Bcode_d I w D S c ∧
      Bcode_d I w D S d ∧ GhWideSubst I w D S E C c d ∧
      (∀ s t, Rd_entry_d s t C ↔ M.mem s S ∧ M.mem t S ∧ GhWideSectionCylinder f g x s t) := by
  obtain ⟨κ,A,ord,space,bc⟩ := code
  have ow := hw.isOrdinal K
  have ⟨ν,ov,ws,ks⟩ : ∃ ν, M.IsOrdinal ν ∧ M.MemberSubset w ν ∧ M.MemberSubset κ ν := by
    rcases KP.ordinal_trichotomy_l K ow ord with eq|lt|gt
    · subst κ
      exact ⟨w,ow,fun _ => id,fun _ => id⟩
    · exact ⟨κ,ord,ord.transitive.memberSubset lt,fun _ => id⟩
    · exact ⟨w,ow,fun _ => id,ow.transitive.memberSubset gt⟩
  obtain ⟨D,ds⟩ := ZF.fseq_space_exists_l I Z hw ν
  obtain ⟨T,R,L,B,p,t⟩ := bc
  have bc' : Bcode_d I w D S c :=
    ⟨T,R,L,B,p,gh_wide_btree_alphabet_lift Z space ds ks t⟩
  have ww := ZF.exists_inclusionInjection Z I (show M.MemberSubset w w from fun _ h => h)
  obtain ⟨e,ei⟩ := ZF.fseq_bound_l I Z hw ⟨ZF.omega_cardinal_l I Z hw,ww⟩ ww fs
  obtain ⟨u,ui⟩ := ZF.exists_inclusionInjection Z I ws
  obtain ⟨E,Ei⟩ := ZF.exists_compositionInjection Z I ei ui
  let φ : BinarySchema 3 := ⟨closedₛ ghWideSectionCylinder_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨fun i => [f,g,x].get i,fun _ => x⟩
  have law s t : φ.denote ρ s t ↔ GhWideSectionCylinder f g x s t := by
    simp only [φ,schema_eval,ghWideSectionCylinder_sat_l Z.1]
    rfl
  obtain ⟨C,_,raw⟩ := ZF.exists_setRelationOn_of_denote Z I φ ρ S
  have rel s t : Rd_entry_d s t C ↔ M.mem s S ∧ M.mem t S ∧ GhWideSectionCylinder f g x s t :=
    (raw s t).trans (and_congr_right fun _ => and_congr_right fun _ => law s t)
  obtain ⟨d,sub,dc⟩ := gh_wide_subst_exists I Z hw ds Ei (C:=C) bc'
  exact ⟨ν,D,E,C,d,ov,ds,Ei,bc',dc,sub,rel⟩


include Z W in
theorem gh_wide_section_cylinder_absolute (e : FullMap N M) {f g x s t : N.Domain} :
    GhWideSectionCylinder f g x s t ↔
      GhWideSectionCylinder (e.map f) (e.map g) (e.map x) (e.map s) (e.map t) := by
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  have pull := @image_entry_pull_l N M (ZF.modelsKP W) Z.1 e.map e.inj e.full
  constructor
  · intro h i v iv
    obtain ⟨i',v',iv',rfl,rfl⟩ := pull iv
    obtain ⟨a,b,ia,ib,fa,gb⟩ := h i' v' iv'
    exact ⟨e.map a,e.map b,(ent i' a x).mp ia,(ent i' b t).mp ib,
      (ent v' a f).mp fa,(ent v' b g).mp gb⟩
  · intro h i v iv
    obtain ⟨a,b,ia,ib,fa,gb⟩ := h (e.map i) (e.map v) ((ent i v s).mp iv)
    obtain ⟨i',a',ia',ei,rfl⟩ := pull ia
    obtain ⟨i'',b',ib',ei',rfl⟩ := pull ib
    obtain rfl := e.inj ei
    obtain rfl := e.inj ei'
    exact ⟨a',b',ia',ib',(ent v a' f).mpr fa,(ent v b' g).mpr gb⟩

include Z W in
theorem gh_wide_pair_section_full (e : FullMap N M) {w S f g x c : N.Domain}
    (hw : N.IsOmega w) (hw' : M.IsOmega (e.map w))
    (fs : Fseq_space_d J w w S) (idx : Kc_index_d J w f g) (xf : Fn0_d w w x)
    (code : GhWideCode W w S c) :
    ∃ d, GhWideCode W w S d ∧
      ∀ y z, Fn0_d (e.map w) (e.map w) y → GhCodePair (e.map w) (e.map f) (e.map g) (e.map x) y z →
        (GhWideCodeRead Z (e.map w) (e.map S) (e.map d) y ↔ GhWideCodeRead Z (e.map w) (e.map S) (e.map c) z) := by
  obtain ⟨ν,D,E,C,d,ov,ds,Ei,bc,dc,sub,rel⟩ := gh_wide_pair_section_certificate W hw fs idx xf code
  have dn : GhWideCode W w S d := ⟨ν,D,ov,ds,dc⟩
  have sub' := gh_wide_subst_image Z W e hw hw' ds Ei bc sub
  have fs' := image_fseq_l W Z e.map e.inj e.full hw hw' fs
  have ds' := image_fseq_l W Z e.map e.inj e.full hw hw' ds
  have ei' := image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full Ei
  have idx' := idx.image_l W Z e.map e.inj e.full hw
  have xf' := (rq_fn_image_l W Z e.map e.inj e.full _ _ _).mp xf
  have ov' := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mp ov
  have bup {a : N.Domain} (b : Bcode_d J w D S a) : Bcode_d I (e.map w) (e.map D) (e.map S) (e.map a) := by
    obtain ⟨T,R,L,B,p,t⟩ := b
    exact ⟨e.map T,e.map R,e.map L,e.map B,gh_wide_pack_up Z W e p,gh_wide_btree_up Z W e hw hw' ds t⟩
  have bc' := bup bc
  have dc' := bup dc
  have vc : GhWideCode Z (e.map w) (e.map S) (e.map c) := ⟨e.map ν,e.map D,ov',ds',bc'⟩
  have vd : GhWideCode Z (e.map w) (e.map S) (e.map d) := ⟨e.map ν,e.map D,ov',ds',dc'⟩
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  have pull := @image_entry_pull_l N M (ZF.modelsKP W) Z.1 e.map e.inj e.full
  have rel' s t : Rd_entry_d s t (e.map C) ↔
    M.mem s (e.map S) ∧ M.mem t (e.map S) ∧ GhWideSectionCylinder (e.map f) (e.map g) (e.map x) s t := by
    constructor
    · intro st
      obtain ⟨s',t',st',rfl,rfl⟩ := pull st
      obtain ⟨ss,ts,good⟩ := (rel s' t').mp st'
      exact ⟨e.mem.mpr ss,e.mem.mpr ts,(gh_wide_section_cylinder_absolute Z W e).mp good⟩
    · rintro ⟨ss,ts,good⟩
      obtain ⟨s',ss',rfl⟩ := (e.full S s).mp ss
      obtain ⟨t',ts',rfl⟩ := (e.full S t).mp ts
      exact (ent s' t' C).mp ((rel s' t').mpr ⟨ss',ts',(gh_wide_section_cylinder_absolute Z W e).mpr good⟩)
  refine ⟨d,dn,fun y z yf pair => ?_⟩
  have cover s ss : M.MemberSubset s z ↔
    ∃ t, M.mem t (e.map S) ∧ Rd_entry_d s t (e.map C) ∧ M.MemberSubset t y :=
      (gh_wide_section_cylinder_cover Z hw' fs' idx' xf' yf pair ss).trans
        ⟨fun ⟨t,ts,r,su⟩ => ⟨t,ts,(rel' s t).mpr ⟨ss,ts,r⟩,su⟩,
          fun ⟨t,ts,r,su⟩ => ⟨t,ts,((rel' s t).mp r).2.2,su⟩⟩
  exact (gh_wide_code_read_iff Z dc' vd).trans
    ((gh_wide_subst_correct I Z hw' ds' ei' cover bc' sub').trans (gh_wide_code_read_iff Z bc' vc).symm)

#print axioms gh_wide_pair_section_certificate
#print axioms gh_wide_section_cylinder_absolute
#print axioms gh_wide_pair_section_full
end UltimateL.Intro.RankMarker
