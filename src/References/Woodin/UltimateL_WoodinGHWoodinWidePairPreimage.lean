import UltimateL_WoodinGHWoodinWideLeafSubstitution
import UltimateL_WoodinHCNameForward

/-! Actual wide Boolean codes are closed under the first projection of
the fixed real pairing. The prefix relation is a native set, with no
external real-function graph as a parameter. This supplies the
cylindrical embeddings needed for moving to finite-real supports. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive Pmax LargeCardinal
open UltimateL.Sealing UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhWideLeftCylinder / ghWideLeftCylinder_m (f s t) in M :=
  ⟪∀ i a, rd_entry0_sat_l(i,a,s) → ∃ v, rd_entry0_sat_l(i,v,t) ∧ rd_entry0_sat_l(v,a,f)⟫

include Z in
theorem gh_wide_left_cylinder_cover {w S f g x y z s : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d J w w S)
    (ff : Fn0_d w w f) (xf : Fn0_d w w x) (yf : Fn0_d w w y)
    (pair : GhCodePair w f g x y z) (ss : M.mem s S) :
    M.MemberSubset s x ↔ ∃ t, M.mem t S ∧ GhWideLeftCylinder f s t ∧ M.MemberSubset t z := by
  obtain ⟨n,nw,sf⟩ := (fs s).mp ss
  have ow := hw.isOrdinal K
  constructor
  · intro sx
    obtain ⟨t,tf,res,_⟩ := ds_prefix_l J Z hw (fn0_function_l K pair.1) nw
    have sub := (ds_restrict_iff_l J tf (fn0_function_l K pair.1).1).mp res
    refine ⟨t,(fs t).mpr ⟨n,nw,tf⟩,?_,sub⟩
    intro i a ia
    have iaw := sf.output_mem_of_pairMember ia
    have iN := sf.input_mem_of_pairMember ia
    have iw := ow.transitive n nw i iN
    obtain ⟨v,vw,iv⟩ := tf.2.2 i iN
    obtain ⟨b,bw,ib⟩ := yf.2.1 i iw
    obtain ⟨u,up,us⟩ := ia
    obtain ⟨q,qp,qt⟩ := iv
    have iax : Rd_entry_d i a x := ⟨u,up,sx u us⟩
    have ivz : Rd_entry_d i v z := ⟨q,qp,sub q qt⟩
    exact ⟨v,⟨q,qp,qt⟩,(pair.2 i iw a iaw b bw v vw iax ib ivz).1⟩
  · rintro ⟨t,ts,rel,tz⟩ u us
    obtain ⟨i,a,ip⟩ := sf.1.1 u us
    have ia : Rd_entry_d i a s := ⟨u,ip,us⟩
    have iw := ow.transitive n nw i (sf.input_mem_of_pairMember ia)
    obtain ⟨v,iv,va⟩ := rel i a ia
    obtain ⟨_,_,tf⟩ := (fs t).mp ts
    have vw := tf.output_mem_of_pairMember iv
    obtain ⟨p,pp,pt⟩ := iv
    have ivz : Rd_entry_d i v z := ⟨p,pp,tz p pt⟩
    obtain ⟨a',aw',ia'⟩ := xf.2.1 i iw
    obtain ⟨b,bw,ib⟩ := yf.2.1 i iw
    have va' := (pair.2 i iw a' aw' b bw v vw ia' ib ivz).1
    have eq := (fn0_function_l K ff).1.2 v a a' va va'
    obtain ⟨q,qp,qx⟩ := (eq.symm ▸ ia' : Rd_entry_d i a x)
    exact J.unique qp ip ▸ qx

/-- The output is an actual wide code in the object model, once and for
all pairs of reals. The possibly very large ordinal tree is retained. -/
theorem gh_wide_pair_left_preimage {w S f g c : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d J w w S)
    (ff : Fn0_d w w f) (code : GhWideCode Z w S c) :
    ∃ d, GhWideCode Z w S d ∧
      ∀ x y z, Fn0_d w w x → Fn0_d w w y → GhCodePair w f g x y z →
        (GhWideCodeRead Z w S d z ↔ GhWideCodeRead Z w S c x) := by
  obtain ⟨κ,A,ord,space,bc⟩ := code
  have ow := hw.isOrdinal K
  have ⟨ν,ov,ws,ks⟩ : ∃ ν, M.IsOrdinal ν ∧ M.MemberSubset w ν ∧ M.MemberSubset κ ν := by
    rcases KP.ordinal_trichotomy_l K ow ord with eq|lt|gt
    · subst κ
      exact ⟨w,ow,fun _ => id,fun _ => id⟩
    · exact ⟨κ,ord,ord.transitive.memberSubset lt,fun _ => id⟩
    · exact ⟨w,ow,fun _ => id,ow.transitive.memberSubset gt⟩
  obtain ⟨D,ds⟩ := ZF.fseq_space_exists_l J Z hw ν
  obtain ⟨T,R,L,B,p,t⟩ := bc
  have bc' : Bcode_d J w D S c :=
    ⟨T,R,L,B,p,gh_wide_btree_alphabet_lift Z space ds ks t⟩
  have ww := ZF.exists_inclusionInjection Z J (show M.MemberSubset w w from fun _ h => h)
  obtain ⟨e,ei⟩ := ZF.fseq_bound_l J Z hw ⟨ZF.omega_cardinal_l J Z hw,ww⟩ ww fs
  obtain ⟨u,ui⟩ := ZF.exists_inclusionInjection Z J ws
  obtain ⟨E,Ei⟩ := ZF.exists_compositionInjection Z J ei ui
  let φ : BinarySchema 1 := ⟨closedₛ ghWideLeftCylinder_m (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _ => f,fun _ => f⟩
  have law s t : φ.denote ρ s t ↔ GhWideLeftCylinder f s t := by
    simp only [φ,schema_eval,ghWideLeftCylinder_sat_l Z.1]
    rfl
  obtain ⟨C,_,raw⟩ := ZF.exists_setRelationOn_of_denote Z J φ ρ S
  have rel s t : Rd_entry_d s t C ↔ M.mem s S ∧ M.mem t S ∧ GhWideLeftCylinder f s t :=
    (raw s t).trans (and_congr_right fun _ => and_congr_right fun _ => law s t)
  obtain ⟨d,sub,dc⟩ := gh_wide_subst_exists J Z hw ds Ei (C:=C) bc'
  have vd : GhWideCode Z w S d := ⟨ν,D,ov,ds,dc⟩
  have vc : GhWideCode Z w S c := ⟨ν,D,ov,ds,bc'⟩
  refine ⟨d,vd,fun x y z xf yf pair => ?_⟩
  have cover s ss : M.MemberSubset s x ↔
    ∃ t, M.mem t S ∧ Rd_entry_d s t C ∧ M.MemberSubset t z :=
    (gh_wide_left_cylinder_cover Z hw fs ff xf yf pair ss).trans
      ⟨fun ⟨t,ts,r,su⟩ => ⟨t,ts,(rel s t).mpr ⟨ss,ts,r⟩,su⟩,
        fun ⟨t,ts,r,su⟩ => ⟨t,ts,((rel s t).mp r).2.2,su⟩⟩
  exact (gh_wide_code_read_iff Z dc vd).trans
    ((gh_wide_subst_correct J Z hw ds Ei cover bc' sub).trans (gh_wide_code_read_iff Z bc' vc).symm)

#print axioms gh_wide_left_cylinder_cover
#print axioms gh_wide_pair_left_preimage

/-- If the first real of a pair is fixed, read a prefix of the pair
from the fixed real and a prefix of its varying second real. -/
set_predicate GhWideSectionCylinder / ghWideSectionCylinder_m (f g x s t) in M :=
  ⟪∀ i v, rd_entry0_sat_l(i,v,s) → ∃ a b, rd_entry0_sat_l(i,a,x) ∧
    rd_entry0_sat_l(i,b,t) ∧ rd_entry0_sat_l(v,a,f) ∧ rd_entry0_sat_l(v,b,g)⟫

include Z in
theorem gh_wide_section_cylinder_cover {w S f g x y z s : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d J w w S)
    (idx : Kc_index_d J w f g) (xf : Fn0_d w w x) (yf : Fn0_d w w y)
    (pair : GhCodePair w f g x y z) (ss : M.mem s S) :
    M.MemberSubset s z ↔ ∃ t, M.mem t S ∧ GhWideSectionCylinder f g x s t ∧ M.MemberSubset t y := by
  obtain ⟨n,nw,sf⟩ := (fs s).mp ss
  have ow := hw.isOrdinal K
  constructor
  · intro sz
    obtain ⟨t,tf,res,_⟩ := ds_prefix_l J Z hw (fn0_function_l K yf) nw
    have sub := (ds_restrict_iff_l J tf (fn0_function_l K yf).1).mp res
    refine ⟨t,(fs t).mpr ⟨n,nw,tf⟩,?_,sub⟩
    intro i v iv
    have iN := sf.input_mem_of_pairMember iv
    have vw := sf.output_mem_of_pairMember iv
    have iw := ow.transitive n nw i iN
    obtain ⟨a,aw,ia⟩ := xf.2.1 i iw
    obtain ⟨b,bw,ib⟩ := tf.2.2 i iN
    obtain ⟨u,up,us⟩ := iv
    obtain ⟨q,qp,qt⟩ := ib
    have ivz : Rd_entry_d i v z := ⟨u,up,sz u us⟩
    have iby : Rd_entry_d i b y := ⟨q,qp,sub q qt⟩
    obtain ⟨fa,gb⟩ := pair.2 i iw a aw b bw v vw ia iby ivz
    exact ⟨a,b,ia,⟨q,qp,qt⟩,fa,gb⟩
  · rintro ⟨t,ts,rel,ty⟩ u us
    obtain ⟨i,v,ip⟩ := sf.1.1 u us
    have iv : Rd_entry_d i v s := ⟨u,ip,us⟩
    have iw := ow.transitive n nw i (sf.input_mem_of_pairMember iv)
    obtain ⟨a,b,ia,ib,fa,gb⟩ := rel i v iv
    obtain ⟨_,_,tf⟩ := (fs t).mp ts
    have aw := (fn0_function_l K xf).output_mem_of_pairMember ia
    have bw := tf.output_mem_of_pairMember ib
    obtain ⟨q,qp,qt⟩ := ib
    have iby : Rd_entry_d i b y := ⟨q,qp,ty q qt⟩
    obtain ⟨v',vw',iv'⟩ := pair.1.2.1 i iw
    obtain ⟨fa',gb'⟩ := pair.2 i iw a aw b bw v' vw' ia iby iv'
    have eq := oc_pair_unique_l J Z ((idx.read v a b).mp ⟨fa,gb⟩).2.2
      ((idx.read v' a b).mp ⟨fa',gb'⟩).2.2
    obtain ⟨p,pp,pz⟩ := (eq.symm ▸ iv' : Rd_entry_d i v z)
    exact J.unique pp ip ▸ pz

/-- A genuine wide binary-real payoff has a genuine code for its
section at the fixed first real. No restriction on the original ordinal
alphabet is assumed, and the code construction is internal. -/
theorem gh_wide_pair_section {w S f g x c : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d J w w S)
    (idx : Kc_index_d J w f g) (xf : Fn0_d w w x)
    (code : GhWideCode Z w S c) :
    ∃ d, GhWideCode Z w S d ∧
      ∀ y z, Fn0_d w w y → GhCodePair w f g x y z →
        (GhWideCodeRead Z w S d y ↔ GhWideCodeRead Z w S c z) := by
  obtain ⟨κ,A,ord,space,bc⟩ := code
  have ow := hw.isOrdinal K
  have ⟨ν,ov,ws,ks⟩ : ∃ ν, M.IsOrdinal ν ∧ M.MemberSubset w ν ∧ M.MemberSubset κ ν := by
    rcases KP.ordinal_trichotomy_l K ow ord with eq|lt|gt
    · subst κ
      exact ⟨w,ow,fun _ => id,fun _ => id⟩
    · exact ⟨κ,ord,ord.transitive.memberSubset lt,fun _ => id⟩
    · exact ⟨w,ow,fun _ => id,ow.transitive.memberSubset gt⟩
  obtain ⟨D,ds⟩ := ZF.fseq_space_exists_l J Z hw ν
  obtain ⟨T,R,L,B,p,t⟩ := bc
  have bc' : Bcode_d J w D S c :=
    ⟨T,R,L,B,p,gh_wide_btree_alphabet_lift Z space ds ks t⟩
  have ww := ZF.exists_inclusionInjection Z J (show M.MemberSubset w w from fun _ h => h)
  obtain ⟨e,ei⟩ := ZF.fseq_bound_l J Z hw ⟨ZF.omega_cardinal_l J Z hw,ww⟩ ww fs
  obtain ⟨u,ui⟩ := ZF.exists_inclusionInjection Z J ws
  obtain ⟨E,Ei⟩ := ZF.exists_compositionInjection Z J ei ui
  let φ : BinarySchema 3 := ⟨closedₛ ghWideSectionCylinder_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨fun i => [f,g,x].get i,fun _ => x⟩
  have law s t : φ.denote ρ s t ↔ GhWideSectionCylinder f g x s t := by
    simp only [φ,schema_eval,ghWideSectionCylinder_sat_l Z.1]
    rfl
  obtain ⟨C,_,raw⟩ := ZF.exists_setRelationOn_of_denote Z J φ ρ S
  have rel s t : Rd_entry_d s t C ↔ M.mem s S ∧ M.mem t S ∧ GhWideSectionCylinder f g x s t :=
    (raw s t).trans (and_congr_right fun _ => and_congr_right fun _ => law s t)
  obtain ⟨d,sub,dc⟩ := gh_wide_subst_exists J Z hw ds Ei (C:=C) bc'
  have vd : GhWideCode Z w S d := ⟨ν,D,ov,ds,dc⟩
  have vc : GhWideCode Z w S c := ⟨ν,D,ov,ds,bc'⟩
  refine ⟨d,vd,fun y z yf pair => ?_⟩
  have cover s ss : M.MemberSubset s z ↔
    ∃ t, M.mem t S ∧ Rd_entry_d s t C ∧ M.MemberSubset t y :=
    (gh_wide_section_cylinder_cover Z hw fs idx xf yf pair ss).trans
      ⟨fun ⟨t,ts,r,su⟩ => ⟨t,ts,(rel s t).mpr ⟨ss,ts,r⟩,su⟩,
        fun ⟨t,ts,r,su⟩ => ⟨t,ts,((rel s t).mp r).2.2,su⟩⟩
  exact (gh_wide_code_read_iff Z dc vd).trans
    ((gh_wide_subst_correct J Z hw ds Ei cover bc' sub).trans (gh_wide_code_read_iff Z bc' vc).symm)

#print axioms gh_wide_section_cylinder_cover
#print axioms gh_wide_pair_section
end UltimateL.Intro.RankMarker
