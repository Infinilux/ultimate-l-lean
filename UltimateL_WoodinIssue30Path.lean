import UltimateL_WoodinIssue30Cone

/-!
# Issue 30: build the real of the pointed generic filter

The first result is internal ZF assembly of a directed set of trees.
The trees need only have all levels and provide stems of every
internal length. No choice of an ω-sequence of stems is made.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


set_predicate Issue30Path / issue30Path_m (w L H h) in M using I, Z.1 :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(h,w,w) ∧ ∀ p ∈ H, Branch_d(L,p,h)⟫

set_option maxHeartbeats 1250000 in
theorem issue30_stem_path {w L H : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d I w w L)
    (words : ∀ p, M.mem p H → M.MemberSubset p L)
    (levels : ∀ p, M.mem p H → ∀ n, M.mem n w →
      ∃ t, M.mem t p ∧ Structure.IsSetFunctionFromTo I t n w)
    (dir : ∀ p q, M.mem p H → M.mem q H →
      ∃ r, M.mem r H ∧ M.MemberSubset r p ∧ M.MemberSubset r q)
    (dense : ∀ n, M.mem n w → ∃ q s, M.mem q H ∧
      Structure.IsSetFunctionFromTo I s n w ∧ Issue30Stem (M:=M) q s) :
    ∃ h, Issue30Path Z w L H h ∧ ∀ k, Issue30Path Z w L H k → h = k := by
  have in_all {p s} (ph : M.mem p H) (stem : Issue30Stem (M:=M) p s) {q} (qh : M.mem q H) :
      M.mem s q := by
    obtain ⟨r,rh,rp,rq⟩ := dir p q ph qh
    obtain ⟨n,hn,sn⟩ := (space s).mp (words p ph s stem.1)
    obtain ⟨t,tr,tn⟩ := levels r rh n hn
    exact (issue30_words_same Z sn tn (stem.2 t (rp t tr))).symm ▸ rq t tr
  obtainₛ h, fh, read := ⟪i ∈ w ↦ b ∈ w |
    ∃ p ∈ H, ∃ s, Issue30Stem(p,s) ∧ ⟨i,b⟩[_] ∈ s⟫ using I
  case total =>
    intro i hi
    obtain ⟨n,succ,hn⟩ := hw.1.2 i hi
    obtain ⟨p,s,ph,sn,st⟩ := dense n hn
    obtain ⟨b,_,val⟩ := sn.2.2 i succ.predecessor_mem
    exact ⟨b,p,ph,s,st,val⟩
  case bound =>
    rintro i b _ ⟨p,ph,s,st,val⟩
    obtain ⟨_,_,sn⟩ := (space s).mp (words p ph s st.1)
    exact sn.output_mem_of_pairMember val
  case unique =>
    rintro i _ b c ⟨p,ph,s,st,a⟩ ⟨q,qh,t,stem,d⟩
    rcases st.2 t (in_all qh stem ph) with sub | sub
    · obtain ⟨_,_,tn⟩ := (space t).mp (words q qh t stem.1)
      obtain ⟨u,cu,us⟩ := a
      exact tn.1.2 i b c ⟨u,cu,sub u us⟩ d
    · obtain ⟨_,_,sn⟩ := (space s).mp (words p ph s st.1)
      obtain ⟨u,cu,ut⟩ := d
      exact sn.1.2 i b c a ⟨u,cu,sub u ut⟩
  have initial {p s} (ph : M.mem p H) (stem : Issue30Stem (M:=M) p s) :
      M.MemberSubset s h := by
    obtain ⟨n,hn,sn⟩ := (space s).mp (words p ph s stem.1)
    intro u us
    obtain ⟨i,b,cu,val⟩ := sn.1.1.mem_iff_pairMember.mp us
    have iw := hw.transitive (ZF.modelsKP Z) n hn i (sn.input_mem_of_pairMember val)
    exact fh.1.1.mem_iff_pairMember.mpr ⟨i,b,cu,(read i b).mpr ⟨iw,p,ph,s,stem,val⟩⟩
  refine ⟨h,⟨fh,?_⟩,?_⟩
  · intro p ph t tl th
    obtain ⟨n,hn,tn⟩ := (space t).mp tl
    obtain ⟨q,s,qh,sn,st⟩ := dense n hn
    have eq := ((ds_restrict_iff_l I tn fh.1).mpr th).eq Z.1
      ((ds_restrict_iff_l I sn fh.1).mpr (initial qh st))
    exact eq.symm ▸ in_all qh st ph
  · rintro k ⟨fk,branches⟩
    have inc : M.MemberSubset h k := by
      intro u uh
      obtain ⟨i,b,cu,val⟩ := fh.1.1.mem_iff_pairMember.mp uh
      obtain ⟨_,p,ph,s,st,v⟩ := (read i b).mp val
      have sub := issue30_branch_stem Z hw space (words p ph s st.1) st.2 fk (branches p ph)
      exact sub u (by
        obtain ⟨_,_,sn⟩ := (space s).mp (words p ph s st.1)
        exact sn.1.1.mem_iff_pairMember.mpr ⟨i,b,cu,v⟩)
    exact issue30_words_same Z fh fk (.inl inc)


/- The internal filter supplied by the genuine pointed extension has
a unique path. The checked trees need not be assumed pointed when
tested on all the extension's new reals. -/
set_option maxHeartbeats 1600000 in
theorem issue30_generic_path {w L : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d I w w L) {τ : UnarySchema 3} {P V : M.Domain}
    (ord : Issue30Order (issue30PointedSchema τ) P V)
    {G : M.Domain → Prop} (gen : Generic_d M P V P G) :
    let E := extension_l M Z P V P G
    let ZE := preserves_zf_l ord.1 Z gen
    ∀ k : M.Domain → E.Domain, (∀ d, Gval_d M P V P G d (k d)) →
    ∀ H, (∀ t, E.mem t H ↔ ∃ q, G q ∧ k q = t) →
      ∃ h, Issue30Path ZE (k w) (k L) H h ∧
        ∀ y, Issue30Path ZE (k w) (k L) H y → h = y := by
  intro E ZE k kg H filter
  obtain ⟨p,gp⟩ := gen.inhabited
  obtain ⟨j,jc,kf,ki⟩ := check_map_l ord.1 Z gen gp
  have eq : j = k := funext fun d => (gval_check_map_l ord.1 Z gen gp j jc _ _).mp (kg d)
  subst j
  have kw := image_omega_kp_l k ki kf Z (ZF.modelsKP ZE) hw
  have ks := image_fseq_l Z ZE k ki kf hw kw space
  have sub {a b : M.Domain} (ab : M.MemberSubset a b) : E.MemberSubset (k a) (k b) := by
    intro t ta
    obtain ⟨u,ua,rfl⟩ := (kf a t).mp ta
    exact (image_member_l k ki kf).mpr (ab u ua)
  obtain ⟨read,edges⟩ := issue30_order_reads Z hw space ord
  have good q (gq : G q) := (read q).mp (gen.proper q gq).1
  apply issue30_stem_path ZE kw ks
  · intro r rh
    obtain ⟨q,gq,rfl⟩ := (filter r).mp rh
    exact sub (good q gq).1.1.1
  · intro r rh n hn
    obtain ⟨q,gq,rfl⟩ := (filter r).mp rh
    obtain ⟨m,hm,rfl⟩ := (kf w n).mp hn
    obtain ⟨t,tq⟩ := (good q gq).1.2.1
    obtain ⟨x,_,fx,_,bx,_⟩ := (good q gq).1.2.2 t tq
    obtain ⟨s,sm,rs,_⟩ := ds_prefix_l I Z hw fx hm
    have sq := bx s ((space s).mpr ⟨m,hm,sm⟩) ((ds_restrict_iff_l I sm fx.1).mp rs)
    exact ⟨k s,(image_member_l k ki kf).mpr sq,image_function_l k ki kf sm⟩
  · intro u v uh vh
    obtain ⟨q,gq,rfl⟩ := (filter u).mp uh
    obtain ⟨r,gr,rfl⟩ := (filter v).mp vh
    obtain ⟨s,gs,sq,sr⟩ := gen.directed q r gq gr
    exact ⟨k s,(filter _).mpr ⟨s,gs,rfl⟩,sub ((edges s q).mp sq).2.2,sub ((edges s r).mp sr).2.2⟩
  · intro n hn
    obtain ⟨m,hm,rfl⟩ := (kf w n).mp hn
    obtain ⟨q,s,gq,sm,stem⟩ := issue30_dense_stem Z hw space ord gen hm
    refine ⟨k q,k s,(filter _).mpr ⟨q,gq,rfl⟩,image_function_l k ki kf sm,
      (image_member_l k ki kf).mpr stem.1,?_⟩
    intro t tq
    obtain ⟨u,uq,rfl⟩ := (kf q t).mp tq
    exact Or.imp sub sub (stem.2 u uq)

#print axioms issue30_stem_path
#print axioms issue30_generic_path
end UltimateL.Intro.WeakCollapse
