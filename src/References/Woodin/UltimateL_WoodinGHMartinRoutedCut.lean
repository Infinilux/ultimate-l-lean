import UltimateL_WoodinGHMartinCutMinimum
import UltimateL_WoodinGHMartinActualLanes

/-! First-exit transport for the actual packed witnesses.  The ordinal
part of an evaluation witness is unchanged.  Its input is rerouted at
one digit, and both cuts are at that same least exit. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal LargeCardinal
open UltimateL.Intro.WeakCollapse UltimateL.Sealing.Reduction
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 1500000 in
theorem gh_ms_packed_input {w P Q δ E digit x h f r : M.Domain}
    (chart : GhMSLexChart Z w P Q δ E) (pair : M.IsCartesianProduct J Q w P)
    (digits : ∀ a x, Rd_entry_d a x digit ↔
      ∃ b t, M.mem x w ∧ M.mem b P ∧ J.Codes t x b ∧ Rd_entry_d t a E)
    (xf : Fn0_d w w x) (ff : Fn0_d w P f)
    (zip : Td_zip_d x f h) (rec : Fseq_recode_d J E h r) :
    GhMSInputWord (M:=M) digit r x := by
  intro i a
  constructor
  · intro ia
    obtain ⟨b,bP,ib⟩ := ff.2.1 i (xf.bound_l ia).1
    obtain ⟨t,tp⟩ := J.total a b
    have tq := (pair t).mpr ⟨a,(xf.bound_l ia).2,b,bP,tp⟩
    obtain ⟨c,_,tc⟩ := chart.1.1.1.2.2 t tq
    exact ⟨c,(rec.2 i c).mpr ⟨t,(zip i t).mpr ⟨a,b,ia,ib,tp⟩,tc⟩,
      (digits c a).mpr ⟨b,t,(xf.bound_l ia).2,bP,tp,tc⟩⟩
  · rintro ⟨c,ic,ca⟩
    obtain ⟨t,it,tc⟩ := (rec.2 i c).mp ic
    obtain ⟨b,s,_,_,sp,sc⟩ := (digits c a).mp ca
    have eq : s=t := chart.1.1.2 _ _ _ sc tc
    obtain ⟨d,e,id',ie,tp⟩ := (zip i t).mp it
    have same : a=d := (J.injective (eq ▸ sp) tp).1
    exact same.symm ▸ id'

set_option maxHeartbeats 1500000 in
theorem gh_ms_cut_from_numbered_exit {w R I e n D δ digit G x r k t s c a : M.Domain}
    (real : Baire_d J w R) (nw : M.mem n w)
    (read : ∀ s, M.mem s D ↔ M.mem s I ∧ ∃ i, M.mem i n ∧ Rd_entry_d s i e)
    (closed : ∀ p l u, M.mem p D → M.mem l w → Fn0_d l w u → M.MemberSubset u p → M.mem u D)
    (pf : Fn0_d δ w digit) (gate : GhMSDomainGate (M:=M) w δ I e digit G)
    (xf : Fn0_d w w x) (rf : Fn0_d w δ r) (inp : GhMSInputWord (M:=M) digit r x)
    (ex : GhMartinFirstExit (M:=M) w D x k t s c a) :
    ∃ u, Fn0_d t δ u ∧ M.IsRestrictionOf J u r t ∧ GhMSCut (M:=M) w δ G n r u := by
  let hw := real.1
  obtain ⟨u,uf,cut,_⟩ := ds_prefix_l J Z hw (fn0_function_l K rf) ex.tw
  have ur := (ds_restrict_iff_l J uf (fn0_function_l K rf).1).mp cut
  have fn := fn0_of_function_l K uf
  refine ⟨u,fn,cut,(gh_martin_cut_exact Z hw pf gate nw ex.tw rf xf inp fn ur).mpr ?_⟩
  have domain {j p : M.Domain} (jw : M.mem j w) (jf : Fn0_d j w p) :
      GhMSDomain (M:=M) I e n p ↔ M.mem p D := by
    constructor
    · rintro ⟨q,qi,i,in',pq,qi'⟩
      exact closed q j p ((read q).mpr ⟨qi,i,in',qi'⟩) jw jf pq
    · intro pD
      obtain ⟨pI,i,in',pi⟩ := (read p).mp pD
      exact ⟨p,pI,i,in',fun _ => id,pi⟩
  refine ⟨?_,?_⟩
  · intro q qf qx h'
    have eq : q=c := ((ds_restrict_iff_l J (fn0_function_l K qf) (fn0_function_l K xf).1).mpr qx).eq Z.1
      ((ds_restrict_iff_l J (fn0_function_l K ex.child) (fn0_function_l K xf).1).mpr ex.child_prefix)
    exact ex.child_missing (eq ▸ (domain ex.tw qf).mp h')
  · intro j jt q qf qx
    exact (domain (hw.transitive K t ex.tw j jt) qf).mpr (ex.earlier j q jt qf qx)

theorem gh_ms_cut_from_exit {w R I e n D U V F o o' z g h L H A B δ digit G x r k t s c a : M.Domain}
    (real : Baire_d J w R) (nw : M.mem n w)
    (data : GhMSActualRoutes Z w R I e n D U V F o o' z g h L H A B)
    (pf : Fn0_d δ w digit) (gate : GhMSDomainGate (M:=M) w δ I e digit G)
    (xf : Fn0_d w w x) (rf : Fn0_d w δ r) (inp : GhMSInputWord (M:=M) digit r x)
    (ex : GhMartinFirstExit (M:=M) w D x k t s c a) :
    ∃ u, Fn0_d t δ u ∧ M.IsRestrictionOf J u r t ∧ GhMSCut (M:=M) w δ G n r u :=
  gh_ms_cut_from_numbered_exit Z real nw data.domain data.closed pf gate xf rf inp ex

set_option maxHeartbeats 1500000 in
theorem gh_ms_packed_cut_exists
    {w R I e n D U V F o o' z g h L H A B δ digit G x r : M.Domain}
    (real : Baire_d J w R) (nw : M.mem n w)
    (data : GhMSActualRoutes Z w R I e n D U V F o o' z g h L H A B)
    (pf : Fn0_d δ w digit) (gate : GhMSDomainGate (M:=M) w δ I e digit G)
    (xf : Fn0_d w w x) (rf : Fn0_d w δ r) (inp : GhMSInputWord (M:=M) digit r x) :
    ∃ u, GhMSCut (M:=M) w δ G n r u := by
  obtain ⟨k,t,s,c,a,ex⟩ := gh_martin_first_exit Z real.1 data.finite data.words data.root xf
  obtain ⟨u,_,_,cu⟩ := gh_ms_cut_from_exit Z real nw data pf gate xf rf inp ex
  exact ⟨u,cu⟩

set_option maxHeartbeats 1900000 in
theorem gh_ms_compare_changed_prefixes
    {w P Q δ J₀ x y f h₀ h₁ r₀ r₁ u v t j b b' : M.Domain}
    (hw : M.IsOmega w) (tw : M.mem t w) (jw : M.mem j w) (jt : M.mem j t)
    (chart : GhMSLexChart Z w P Q δ J₀)
    (xf : Fn0_d w w x) (yf : Fn0_d w w y) (ff : Fn0_d w P f)
    (hf : Fn0_d w Q h₀) (hf' : Fn0_d w Q h₁)
    (zip : Td_zip_d x f h₀) (zip' : Td_zip_d y f h₁)
    (rec : Fseq_recode_d J J₀ h₀ r₀) (rec' : Fseq_recode_d J J₀ h₁ r₁)
    (uf : Fn0_d t δ u) (vf : Fn0_d t δ v) (ur : M.IsRestrictionOf J u r₀ t) (vr : M.IsRestrictionOf J v r₁ t)
    (jb : Rd_entry_d j b x) (jb' : Rd_entry_d j b' y) (chg : GhMartinChange (M:=M) w j b' x y)
    (nondec : b = b' ∨ M.mem b b') :
    GhMSCutLex (M:=M) w u v ∧ (M.mem b b' → GhMSWordStrict (M:=M) w u v) := by
  have fixed {k d} (ne : k ≠ j) (kw : M.mem k w) : Rd_entry_d k d x ↔ Rd_entry_d k d y := by
    refine ⟨fun kd => (chg k d).mpr ⟨kw,.inr ⟨ne,kd⟩⟩,?_⟩
    intro kd
    exact (((chg k d).mp kd).2.resolve_left (fun e => ne e.1)).2
  have samePrefix : GhAgree (M:=M) j x y := fun k kj d =>
    fixed (fun eq => KP.mem_irrefl_d K j (eq ▸ kj)) (hw.transitive K j jw k kj)
  have packed {i : M.Domain} : GhAgree (M:=M) i r₀ r₁ ↔ GhAgree (M:=M) i x y ∧ GhAgree (M:=M) i f f :=
    gh_martin_packed_prefix_agree Z chart xf ff hf yf ff hf' zip zip' rec rec'
  have near : GhAgree (M:=M) j u v := by
    intro k kj d
    have kt := ((hw.isOrdinal K).mem tw).transitive j jt k kj
    have same := packed.mpr ⟨samePrefix,fun _ _ _ => Iff.rfl⟩
    exact ((ur.2 k d).trans (and_iff_right kt)).trans
      ((same k kj d).trans ((vr.2 k d).trans (and_iff_right kt)).symm)
  have strictCut (lt : M.mem b b') : GhMSWordStrict (M:=M) w u v := by
    obtain ⟨a,aP,ja⟩ := ff.2.1 j jw
    obtain ⟨p,pp⟩ := J.total b a
    obtain ⟨q,qp⟩ := J.total b' a
    have jp := (zip j p).mpr ⟨b,a,jb,ja,pp⟩
    have jq := (zip' j q).mpr ⟨b',a,jb',ja,qp⟩
    obtain ⟨k,_,pk⟩ := chart.1.1.1.2.2 p (hf.bound_l jp).2
    obtain ⟨l,_,ql⟩ := chart.1.1.1.2.2 q (hf'.bound_l jq).2
    have jk := (ur.2 j k).mpr ⟨jt,(rec.2 j k).mpr ⟨p,jp,pk⟩⟩
    have jl := (vr.2 j l).mpr ⟨jt,(rec'.2 j l).mpr ⟨q,jq,ql⟩⟩
    exact ⟨j,jw,near,k,l,jk,jl,(chart.2 p q b a b' a k l (xf.bound_l jb).2 aP
      (yf.bound_l jb').2 aP pp qp pk ql).mpr (.inl lt)⟩
  refine ⟨?_,strictCut⟩
  rcases nondec with eq | lt
  · left
    have all : GhAgree (M:=M) t x y := by
      intro k kt d
      have kw := hw.transitive K t tw k kt
      by_cases e : k=j
      · subst k
        exact ⟨fun jd => ((fn0_function_l K xf).1.2 _ _ _ jb jd) ▸ eq.symm ▸ jb',
          fun j'd => ((fn0_function_l K yf).1.2 _ _ _ jb' j'd) ▸ eq ▸ jb⟩
      · exact fixed e kw
    have same := packed.mpr ⟨all,fun _ _ _ => Iff.rfl⟩
    have eq' : u=v := by
      apply Fn0_d.ext_l Z.1 uf vf
      intro i it
      obtain ⟨d,_,id'⟩ := uf.2.1 i it
      exact ⟨d,id',(vr.2 i d).mpr ⟨it,(same i it d).mp ((ur.2 i d).mp id').2⟩⟩
    exact eq' ▸ fun _ => Iff.rfl
  · exact .inr (strictCut lt)

set_option maxHeartbeats 2100000 in
theorem gh_ms_route_packed_cuts
    {w R I e n D U V F o o' z g h L H A B P Q δ J₀ digit G tag x y f h₀ h₁ r₀ r₁ : M.Domain}
    (real : Baire_d J w R) (nw : M.mem n w)
    (data : GhMSActualRoutes Z w R I e n D U V F o o' z g h L H A B)
    (chart : GhMSLexChart Z w P Q δ J₀) (pair : M.IsCartesianProduct J Q w P)
    (pf : Fn0_d δ w digit) (gate : GhMSDomainGate (M:=M) w δ I e digit G)
    (digits : ∀ a x, Rd_entry_d a x digit ↔
      ∃ b t, M.mem x w ∧ M.mem b P ∧ J.Codes t x b ∧ Rd_entry_d t a J₀)
    (xf : Fn0_d w w x) (yf : Fn0_d w w y) (ff : Fn0_d w P f)
    (hf : Fn0_d w Q h₀) (hf' : Fn0_d w Q h₁) (rf : Fn0_d w δ r₀) (rf' : Fn0_d w δ r₁)
    (zip : Td_zip_d x f h₀) (zip' : Td_zip_d y f h₁)
    (rec : Fseq_recode_d J J₀ h₀ r₀) (rec' : Fseq_recode_d J J₀ h₁ r₁)
    (move : GhMartinTransport (M:=M) w D F tag x y) :
    ∃ u v, GhMSCut (M:=M) w δ G n r₀ u ∧ GhMSCut (M:=M) w δ G n r₁ v ∧
      GhMSCutLex (M:=M) w u v ∧ ((∃ b, M.mem b tag) → GhMSWordStrict (M:=M) w u v) := by
  let hw := real.1
  have copied := move
  obtain ⟨k,t,s,c,a,_,_,_,_,d,c',ex,_,_,_,_,_,ex'⟩ := copied
  have exit := gh_martin_cut_code.mp ex
  have exit' := gh_martin_cut_code.mp ex'
  have in₀ := gh_ms_packed_input Z chart pair digits xf ff zip rec
  have in₁ := gh_ms_packed_input Z chart pair digits yf ff zip' rec'
  obtain ⟨u,uf,ur,uc⟩ := gh_ms_cut_from_exit Z real nw data pf gate xf rf in₀ exit
  obtain ⟨v,vf,vr,vc⟩ := gh_ms_cut_from_exit Z real nw data pf gate yf rf' in₁ exit'
  obtain ⟨j,b,b',jw,jb,jb',chg,nondec,strict,inside⟩ := gh_martin_route_safe Z hw data.rows move
  have jt := inside t c exit.tw exit.child exit.child_prefix exit.child_missing
  obtain ⟨le,strictCut⟩ := gh_ms_compare_changed_prefixes Z hw exit.tw jw jt chart xf yf ff hf hf' zip zip' rec rec'
    uf vf ur vr jb jb' chg nondec
  exact ⟨u,v,uc,vc,le,fun h => strictCut (strict h)⟩

#print axioms gh_ms_packed_input
#print axioms gh_ms_cut_from_numbered_exit
#print axioms gh_ms_compare_changed_prefixes
#print axioms gh_ms_cut_from_exit
#print axioms gh_ms_packed_cut_exists
#print axioms gh_ms_route_packed_cuts
end UltimateL.Intro.RankMarker
