import UltimateL_WoodinGHWoodinWidePairPreimage
import UltimateL_WoodinGHWoodinWideLeafAbsolute
import YesMetaZFC.SetTheory.Pmax.Parameter.HCExternalImage

/-! A first-coordinate preimage chosen in a full inner model has the
right literal interpretation even on all of the outer reals. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive Pmax LargeCardinal
open UltimateL.Sealing UltimateL.Intro.Remark44.Bounded
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

theorem gh_wide_pair_left_certificate {w S f c : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d I w w S)
    (_ff : Fn0_d w w f)
    (code : GhWideCode Z w S c) :
    ∃ ν D E C d, M.IsOrdinal ν ∧ Fseq_space_d I w ν D ∧
      M.IsSetInjectionFromTo I E S ν ∧ Bcode_d I w D S c ∧
      Bcode_d I w D S d ∧ GhWideSubst I w D S E C c d ∧
      (∀ s t, Rd_entry_d s t C ↔ M.mem s S ∧ M.mem t S ∧ GhWideLeftCylinder f s t) := by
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
  let φ : BinarySchema 1 := ⟨closedₛ ghWideLeftCylinder_m (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _ => f,fun _ => f⟩
  have law s t : φ.denote ρ s t ↔ GhWideLeftCylinder f s t := by
    simp only [φ,schema_eval,ghWideLeftCylinder_sat_l Z.1]
    rfl
  obtain ⟨C,_,raw⟩ := ZF.exists_setRelationOn_of_denote Z I φ ρ S
  have rel s t : Rd_entry_d s t C ↔ M.mem s S ∧ M.mem t S ∧ GhWideLeftCylinder f s t :=
    (raw s t).trans (and_congr_right fun _ => and_congr_right fun _ => law s t)
  obtain ⟨d,sub,dc⟩ := gh_wide_subst_exists I Z hw ds Ei (C:=C) bc'
  exact ⟨ν,D,E,C,d,ov,ds,Ei,bc',dc,sub,rel⟩


include Z W in
theorem gh_wide_left_cylinder_absolute (e : FullMap N M) {f s t : N.Domain} :
    GhWideLeftCylinder f s t ↔
      GhWideLeftCylinder (e.map f) (e.map s) (e.map t) := by
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  have pull := @image_entry_pull_l N M (ZF.modelsKP W) Z.1 e.map e.inj e.full
  constructor
  · intro h i a ia
    obtain ⟨i',a',ia',rfl,rfl⟩ := pull ia
    obtain ⟨v,iv,va⟩ := h i' a' ia'
    exact ⟨e.map v,(ent i' v t).mp iv,(ent v a' f).mp va⟩
  · intro h i a ia
    obtain ⟨v,iv,va⟩ := h (e.map i) (e.map a) ((ent i a s).mp ia)
    obtain ⟨i',v',iv',ei,rfl⟩ := pull iv
    obtain rfl := e.inj ei
    exact ⟨v',iv',(ent v' a f).mpr va⟩

include Z W in
theorem gh_wide_pair_left_full (e : FullMap N M) {w S f g c : N.Domain}
    (hw : N.IsOmega w) (hw' : M.IsOmega (e.map w))
    (fs : Fseq_space_d J w w S) (ff : Fn0_d w w f)
    (code : GhWideCode W w S c) :
    ∃ d, GhWideCode W w S d ∧
      ∀ x y z, Fn0_d (e.map w) (e.map w) x → Fn0_d (e.map w) (e.map w) y → GhCodePair (e.map w) (e.map f) (e.map g) x y z →
        (GhWideCodeRead Z (e.map w) (e.map S) (e.map d) z ↔ GhWideCodeRead Z (e.map w) (e.map S) (e.map c) x) := by
  obtain ⟨ν,D,E,C,d,ov,ds,Ei,bc,dc,sub,rel⟩ := gh_wide_pair_left_certificate W hw fs ff code
  have dn : GhWideCode W w S d := ⟨ν,D,ov,ds,dc⟩
  have sub' := gh_wide_subst_image Z W e hw hw' ds Ei bc sub
  have fs' := image_fseq_l W Z e.map e.inj e.full hw hw' fs
  have ds' := image_fseq_l W Z e.map e.inj e.full hw hw' ds
  have ei' := image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full Ei
  have ff' := (rq_fn_image_l W Z e.map e.inj e.full _ _ _).mp ff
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
    M.mem s (e.map S) ∧ M.mem t (e.map S) ∧ GhWideLeftCylinder (e.map f) s t := by
    constructor
    · intro st
      obtain ⟨s',t',st',rfl,rfl⟩ := pull st
      obtain ⟨ss,ts,good⟩ := (rel s' t').mp st'
      exact ⟨e.mem.mpr ss,e.mem.mpr ts,(gh_wide_left_cylinder_absolute Z W e).mp good⟩
    · rintro ⟨ss,ts,good⟩
      obtain ⟨s',ss',rfl⟩ := (e.full S s).mp ss
      obtain ⟨t',ts',rfl⟩ := (e.full S t).mp ts
      exact (ent s' t' C).mp ((rel s' t').mpr ⟨ss',ts',(gh_wide_left_cylinder_absolute Z W e).mpr good⟩)
  refine ⟨d,dn,fun x y z xf yf pair => ?_⟩
  have cover s ss : M.MemberSubset s x ↔
    ∃ t, M.mem t (e.map S) ∧ Rd_entry_d s t (e.map C) ∧ M.MemberSubset t z :=
      (gh_wide_left_cylinder_cover Z hw' fs' ff' xf yf pair ss).trans
        ⟨fun ⟨t,ts,r,su⟩ => ⟨t,ts,(rel' s t).mpr ⟨ss,ts,r⟩,su⟩,
          fun ⟨t,ts,r,su⟩ => ⟨t,ts,((rel' s t).mp r).2.2,su⟩⟩
  exact (gh_wide_code_read_iff Z dc' vd).trans
    ((gh_wide_subst_correct I Z hw' ds' ei' cover bc' sub').trans (gh_wide_code_read_iff Z bc' vc).symm)

#print axioms gh_wide_pair_left_certificate
#print axioms gh_wide_left_cylinder_absolute
#print axioms gh_wide_pair_left_full
end UltimateL.Intro.RankMarker
