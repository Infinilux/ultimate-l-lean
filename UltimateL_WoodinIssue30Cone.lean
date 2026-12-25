import UltimateL_WoodinIssue30Pointed

/-!
# Issue 30: closure under any nonempty stem restriction

Every branch through the restriction has the requested stem.
For the finite-program clause retain the same machine and take the
longer of the old parameter and the new stem. No externally standard
lengths or indices are used.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


variable {w L : M.Domain} (hw : M.IsOmega w) (space : Fseq_space_d I w w L)

include hw space in
theorem issue30_words_compare {s t f : M.Domain} (hs : M.mem s L) (ht : M.mem t L)
    (fn : Structure.IsSetFunction I f) (sf : M.MemberSubset s f) (tf : M.MemberSubset t f) :
    Issue30Comp (M:=M) s t := by
  obtain ⟨n,hn,sn⟩ := (space s).mp hs
  obtain ⟨m,hm,tm⟩ := (space t).mp ht
  exact ds_prefix_compare_l I Z.1 (hw.isOrdinal (ZF.modelsKP Z)) hn hm sn tm fn sf tf

theorem issue30_words_same {s t n : M.Domain} (sn : Structure.IsSetFunctionFromTo I s n w)
    (tn : Structure.IsSetFunctionFromTo I t n w) (comp : Issue30Comp (M:=M) s t) : s = t := by
  rcases comp with h | h
  · exact ((ds_restrict_iff_l I sn tn.1).mpr h).eq Z.1
      ((ds_restrict_iff_l I tn tn.1).mpr (fun _ p => p))
  · exact (((ds_restrict_iff_l I tn sn.1).mpr h).eq Z.1
      ((ds_restrict_iff_l I sn sn.1).mpr (fun _ p => p))).symm

include hw space in
theorem issue30_branch_stem {s q h : M.Domain} (hs : M.mem s L)
    (stem : ∀ t, M.mem t q → Issue30Comp (M:=M) s t)
    (fh : Structure.IsSetFunctionFromTo I h w w) (bh : Branch_d L q h) :
    M.MemberSubset s h := by
  obtain ⟨n,hn,sn⟩ := (space s).mp hs
  obtain ⟨t,tn,rt,_⟩ := ds_prefix_l I Z hw fh hn
  have th := (ds_restrict_iff_l I tn fh.1).mp rt
  have tq := bh t ((space t).mpr ⟨n,hn,tn⟩) th
  exact (issue30_words_same Z sn tn (stem t tq)).symm ▸ th

include hw space in
private theorem comparable_drop {s u t : M.Domain} (hs : M.mem s L) (hu : M.mem u L)
    (ht : M.mem t L) (su : M.MemberSubset s u) (comp : Issue30Comp (M:=M) u t) :
    Issue30Comp (M:=M) s t := by
  rcases comp with ut | tu
  · exact .inl (fun x hx => ut x (su x hx))
  · obtain ⟨_,_,fn⟩ := (space u).mp hu
    exact issue30_words_compare Z hw space hs ht fn.1 su tu

include hw space in
theorem issue30_pointed_cone {τ : UnarySchema 3} {p s : M.Domain}
    (good : Issue30Pointed Z τ w L p) (sp : M.mem s p) :
    ∃ q, Issue30Pointed Z τ w L q ∧
      (∀ t, M.mem t q ↔ M.mem t p ∧ Issue30Comp (M:=M) s t) := by
  obtainₛ q, read := ⟪t ∈ p | Issue30Comp(s,t)⟫
  obtain ⟨⟨tree,_,split⟩,pointed⟩ := good
  have sl := tree.1 s sp
  have stem t (tq : M.mem t q) := ((read t).mp tq).2
  have sub t (tq : M.mem t q) := ((read t).mp tq).1
  have lift {h} (fh : Structure.IsSetFunctionFromTo I h w w) (bh : Branch_d L p h)
      (sh : M.MemberSubset s h) : Branch_d L q h :=
    fun t tl th => (read t).mpr ⟨bh t tl th,issue30_words_compare Z hw space sl tl fh.1 sh th⟩
  refine ⟨q,⟨⟨⟨fun t tq => tree.1 _ (sub t tq),?_⟩,⟨s,(read s).mpr ⟨sp,.inl (fun _ x => x)⟩⟩,?_⟩,?_⟩,read⟩
  · intro t tq u ul ut
    have comp := comparable_drop Z hw space ul (tree.1 _ (sub t tq)) sl ut (Or.symm (stem t tq))
    exact (read u).mpr ⟨tree.2 t (sub t tq) u ul ut,Or.symm comp⟩
  · intro t tq
    rcases stem t tq with st | ts
    · obtain ⟨h,k,fh,fk,bh,bk,th,tk,ne⟩ := split t (sub t tq)
      exact ⟨h,k,fh,fk,lift fh bh (fun x hx => th x (st x hx)),
        lift fk bk (fun x hx => tk x (st x hx)),th,tk,ne⟩
    · obtain ⟨h,k,fh,fk,bh,bk,sh,sk,ne⟩ := split s sp
      exact ⟨h,k,fh,fk,lift fh bh sh,lift fk bk sk,
        fun x hx => sh x (ts x hx),fun x hx => sk x (ts x hx),ne⟩
  · intro h fh bh
    have sh := issue30_branch_stem Z hw space sl stem fh bh
    obtain ⟨e,ew,a,al,ah,old,run⟩ := pointed h fh (fun t tl th => sub t (bh t tl th))
    have big : ∃ u, M.mem u L ∧ M.MemberSubset u h ∧ M.MemberSubset a u ∧ M.MemberSubset s u ∧
        (∀ v, M.mem v q → Issue30Comp (M:=M) u v) := by
      rcases issue30_words_compare Z hw space al sl fh.1 ah sh with h | h
      · exact ⟨s,sl,sh,h,(fun _ x => x),stem⟩
      · exact ⟨a,al,ah,(fun _ x => x),h,fun v vq => old v (sub v vq)⟩
    obtain ⟨u,ul,uh,au,su,all⟩ := big
    refine ⟨e,ew,u,ul,uh,all,fun t tl ut => ?_⟩
    have st := comparable_drop Z hw space sl ul tl su ut
    have same : M.mem t q ↔ M.mem t p := (read t).trans ⟨And.left,fun x => ⟨x,st⟩⟩
    obtain ⟨b,bw,rb,uniq,yes,no⟩ := run t tl (comparable_drop Z hw space al ul tl au ut)
    exact ⟨b,bw,rb,uniq,yes.trans same.symm,no.trans (not_congr same.symm)⟩


include hw space in
theorem issue30_order_reads {τ : UnarySchema 3} {P V : M.Domain}
    (ord : Issue30Order (issue30PointedSchema τ) P V) :
    (∀ p, M.mem p P ↔ Issue30Pointed Z τ w L p) ∧
      (∀ p q, Entry_d M p q V ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q) := by
  obtain ⟨P',V',ord',read,edges⟩ := issue30_pointed_order Z τ hw space
  obtain ⟨rfl,rfl⟩ := issue30Order_unique _ Z.1 ord ord'
  exact ⟨read,edges⟩

set_predicate Issue30Stem / issue30Stem_m (q s) in M :=
  ⟪s ∈ q ∧ ∀ t ∈ q, Issue30Comp(s,t)⟫

include hw space in
theorem issue30_dense_stem {τ : UnarySchema 3} {P V : M.Domain}
    (ord : Issue30Order (issue30PointedSchema τ) P V)
    {G : M.Domain → Prop} (gen : Generic_d M P V P G)
    {n : M.Domain} (hn : M.mem n w) :
    ∃ q s, G q ∧ Structure.IsSetFunctionFromTo I s n w ∧ Issue30Stem (M:=M) q s := by
  obtain ⟨read,edges⟩ := issue30_order_reads Z hw space ord
  obtainₛ D, hd := ⟪q ∈ P | ∃ s, Formula.satisfies_isFunctionFromTo_iff(s,n,w) ∧ Issue30Stem(q,s)⟫ using I
  obtain ⟨p,gp⟩ := gen.inhabited
  have dense : Dense_d M P V P (fun q => M.mem q D) p := by
    intro q hq
    have ptr := (read q).mp hq.1
    obtain ⟨t,tq⟩ := ptr.1.2.1
    obtain ⟨h,_,fh,_,bh,_⟩ := ptr.1.2.2 t tq
    obtain ⟨s,sn,rs,_⟩ := ds_prefix_l I Z hw fh hn
    have sq := bh s ((space s).mpr ⟨n,hn,sn⟩) ((ds_restrict_iff_l I sn fh.1).mp rs)
    obtain ⟨r,pr,cut⟩ := issue30_pointed_cone Z hw space ptr sq
    have rp := (read r).mpr pr
    have rr := (edges r q).mpr ⟨rp,hq.1,fun u hu => ((cut u).mp hu).1⟩
    exact ⟨r,⟨rp,fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ rp),rr⟩,
      (hd r).mpr ⟨rp,s,sn,(cut s).mpr ⟨sq,.inl (fun _ x => x)⟩,fun u hu => ((cut u).mp hu).2⟩⟩
  obtain ⟨q,gq,qd⟩ := gen.meets p gp D dense
  obtain ⟨_,s,sn,stem⟩ := (hd q).mp qd
  exact ⟨q,s,gq,sn,stem⟩

#print axioms issue30_pointed_cone
#print axioms issue30_branch_stem
#print axioms issue30_dense_stem
end UltimateL.Intro.WeakCollapse
