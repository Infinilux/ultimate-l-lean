import UltimateL_WoodinRemark44RealSkolem
import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import YesMetaZFC.SetTheory.DependentChoice
import YesMetaZFC.SetTheory.Descriptive.RealPair.Finite
import YesMetaZFC.Model.SetTheory.Embedding.Elementary

/-! Choice-free real-surjected elementary hulls over a relative Jensen class.
The whole chain of charts, and its final real surjection, are internal. -/
namespace UltimateL.Intro.Remark44.Bounded
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

/-- The canonical finite tape decoder is total on Baire reals once the
internal finite length is supplied. -/
theorem finite_real_tape_decode {ω R n r : M.Domain}
    (real : Baire_d I ω R) (nω : M.mem n ω) (rR : M.mem r R) :
    ∃ s, Fr_read_d I ω R n r s := by
  have rf := (real.2 r).mp rR
  have hω := real.1
  have hKP := ZF.modelsKP Z
  have ord := hω.isOrdinal hKP
  obtainₛ (point) s,sF,spec := ⟪i ∈ n ↦ x ∈ R | Fn0_d(ω,ω,x) ∧ (∀ j v,
    rd_entry0_sat_l(j,v,x) ↔ j ∈ ω ∧ (∃ k, oc_pair_sat_l(i,j,k) ∧ rd_entry0_sat_l(k,v,r)))⟫ using I
  case value =>
    intro i hi
    have iω := ord.transitive n nω i hi
    obtainₛ (point) x,xF,ex := ⟪j ∈ ω ↦ v ∈ ω | ∃ k, oc_pair_sat_l(i,j,k) ∧ rd_entry0_sat_l(k,v,r)⟫ using I
    case value =>
      intro j jω
      obtain ⟨k,hk⟩ := oc_pair_exists_l I Z (ord.mem iω) (ord.mem jω)
      have kω := oc_pair_natural_l I Z hω iω jω hk
      obtain ⟨v,vω,kv⟩ := rf.2.2 k kω
      refine ⟨v,vω,⟨k,hk,kv⟩,?_⟩
      rintro w ⟨k',hk',kw⟩
      have eq := oc_pair_unique_l I Z hk hk'
      subst k'
      exact rf.1.2 k v w kv kw
    have fx : ∀ j v, Rd_entry_d j v x ↔ M.mem j ω ∧ ∃ k, Oc_pair_d I i j k ∧ Rd_entry_d k v r := ex
    exact ⟨x,(real.2 x).mpr xF,⟨fn0_of_function_l hKP xF,fx⟩,fun y hy =>
      xF.1.1.eq_of_pairMember_iff Z.1 (fn0_function_l hKP hy.1).1.1
        (fun j v => (ex j v).trans (hy.2 j v).symm)⟩
  have fn := fn0_of_function_l hKP sF
  exact ⟨s,fn,fun i x h j v => ((spec i x).mp h).2.2 j v⟩

private abbrev SkCover (R X : M.Domain) : Prop :=
  ∃ f, M.IsSetFunctionFromTo I f R X ∧ M.IsSetSurjectiveOnto I f R X

private theorem real_pair_chart_uniqueness {ω R J x y u v t : M.Domain}
    (real : Baire_d I ω R) (pair : Npair_d I ω J)
    (hx : M.mem x R) (hy : M.mem y R) (hu : M.mem u R) (hv : M.mem v R)
    (ht : Rp_d I J x y t) (ht' : Rp_d I J u v t) : x = u ∧ y = v :=
  rp_injective_l I Z.1 pair ((real.2 x).mp hx) ((real.2 y).mp hy)
    ((real.2 u).mp hu) ((real.2 v).mp hv) ht ht'

/-- Internal finite lists over Baire space form an actual real-surjected
set, including lists with externally nonstandard lengths. -/
theorem finite_real_sequences_surj {ω R E : M.Domain}
    (real : Baire_d I ω R) (seq : Fseq_space_d I ω R E) : SkCover Z R E := by
  obtain ⟨e,_,eω⟩ := real.1.1.1
  obtain ⟨J,j⟩ := npair_exists_l I Z real.1
  have ff a (ha : M.mem a R) := fn0_of_function_l (ZF.modelsKP Z) ((real.2 a).mp ha)
  obtainₛ (point) f,fF,fread := ⟪t ∈ R ↦ g ∈ E | ∃ p ∈ R, ∃ r ∈ R, ∃ n ∈ ω,
    Rp_d(J,p,r,t) ∧ rd_entry0_sat_l(e,n,p) ∧ Fr_read_d(ω,R,n,r,g)⟫ using I
  case value =>
    intro t ht
    obtain ⟨p,r,pF,rF,pr⟩ := rp_decode_l I Z j ((real.2 t).mp ht)
    obtain ⟨n,nω,pn⟩ := pF.2.2 e eω
    have pR := (real.2 p).mpr pF
    have rR := (real.2 r).mpr rF
    obtain ⟨g,hg⟩ := finite_real_tape_decode Z real nω rR
    refine ⟨g,(seq g).mpr ⟨n,nω,fn0_function_l (ZF.modelsKP Z) hg.1⟩,
      ⟨p,pR,r,rR,n,nω,pr,pn,hg⟩,?_⟩
    rintro g' ⟨p',hp',r',hr',n',_,pr',pn',hg'⟩
    obtain ⟨rfl,rfl⟩ := real_pair_chart_uniqueness Z real j pR rR hp' hr' pr pr'
    have eq := pF.1.2 e n n' pn pn'
    subst n'
    exact fr_read_unique_l (ZF.modelsKP Z) ff hg hg'
  refine ⟨f,fF,fun g hE => ?_⟩
  obtain ⟨n,nω,fg⟩ := (seq g).mp hE
  obtain ⟨r,fr,hr⟩ := fr_encode_l Z real.1 nω ff (fn0_of_function_l (ZF.modelsKP Z) fg)
  have rF := fn0_function_l (ZF.modelsKP Z) fr
  obtain ⟨p,pF,pr⟩ := ZF.exists_constantFunction Z I (source := ω) nω
  obtain ⟨t,tF,pt⟩ := rp_exists_l I Z j pF rF
  have tR := (real.2 t).mpr tF
  exact ⟨t,tR,(fread t g).mpr ⟨tR,p,(real.2 p).mpr pF,r,(real.2 r).mpr rF,n,nω,pt,
    (pr e n).mpr ⟨eω,rfl⟩,hr⟩⟩

private theorem real_chart_product {ω R A B P : M.Domain}
    (real : Baire_d I ω R) (prod : M.IsCartesianProduct I P A B)
    (coverA : SkCover Z R A) (coverB : SkCover Z R B) : SkCover Z R P := by
  obtain ⟨f,fF,fO⟩ := coverA
  obtain ⟨g,gF,gO⟩ := coverB
  obtain ⟨J,j⟩ := npair_exists_l I Z real.1
  obtainₛ (point) h,hF,edge := ⟪t ∈ R ↦ p ∈ P | ∃ x ∈ R, ∃ y ∈ R, ∃ a ∈ A, ∃ b ∈ B,
    Rp_d(J,x,y,t) ∧ rd_entry0_sat_l(x,a,f) ∧ rd_entry0_sat_l(y,b,g) ∧ kpair0_sat_l(p,a,b)⟫ using I
  case value =>
    intro t ht
    obtain ⟨x,y,fx,fy,dec⟩ := rp_decode_l I Z j ((real.2 t).mp ht)
    have xr := (real.2 x).mpr fx
    have yr := (real.2 y).mpr fy
    obtain ⟨a,aA,xa⟩ := fF.2.2 x xr
    obtain ⟨b,bB,yb⟩ := gF.2.2 y yr
    obtain ⟨p,pAB⟩ := I.total a b
    refine ⟨p,(prod p).mpr ⟨a,aA,b,bB,pAB⟩,⟨x,xr,y,yr,a,aA,b,bB,dec,xa,yb,pAB⟩,?_⟩
    rintro q ⟨x',xr',y',yr',a',_,b',_,dec',xa',yb',qAB⟩
    obtain ⟨rfl,rfl⟩ := real_pair_chart_uniqueness Z real j xr yr xr' yr' dec dec'
    have eqa := fF.1.2 x a a' xa xa'
    have eqb := gF.1.2 y b b' yb yb'
    subst a'; subst b'
    exact I.unique pAB qAB
  refine ⟨h,hF,fun p hp => ?_⟩
  obtain ⟨a,aA,b,bB,pAB⟩ := (prod p).mp hp
  obtain ⟨x,xr,xa⟩ := fO a aA
  obtain ⟨y,yr,yb⟩ := gO b bB
  obtain ⟨t,tF,dec⟩ := rp_exists_l I Z j ((real.2 x).mp xr) ((real.2 y).mp yr)
  have tr := (real.2 t).mpr tF
  exact ⟨t,tr,(edge t p).mpr ⟨tr,x,xr,y,yr,a,aA,b,bB,dec,xa,yb,pAB⟩⟩

private theorem real_chart_omega {ω R : M.Domain} (real : Baire_d I ω R) : SkCover Z R ω := by
  obtain ⟨e,_,eω⟩ := real.1.1.1
  obtainₛ (point) f,fF,read := ⟪r ∈ R ↦ n ∈ ω | rd_entry0_sat_l(e,n,r)⟫ using I
  case value =>
    intro r hr
    have rf := (real.2 r).mp hr
    obtain ⟨n,nω,en⟩ := rf.2.2 e eω
    exact ⟨n,nω,en,fun m em => rf.1.2 e n m en em⟩
  refine ⟨f,fF,fun n nω => ?_⟩
  obtain ⟨r,fr,law⟩ := ZF.exists_constantFunction Z I (source := ω) nω
  have rR := (real.2 r).mpr fr
  exact ⟨r,rR,(read r n).mpr ⟨rR,(law e n).mpr ⟨eω,rfl⟩⟩⟩

private theorem real_chart_of_countable {ω R C : M.Domain} (real : Baire_d I ω R)
    (small : M.CardinalLessOrEqual I C ω) (nonempty : ∃ x, M.mem x C) : SkCover Z R C := by
  obtain ⟨g,gI⟩ := small
  obtain ⟨f,fF,fO⟩ := real_chart_omega Z real
  obtain ⟨u,hu⟩ := nonempty
  obtainₛ (point) h,hF,read := ⟪r ∈ R ↦ x ∈ C | ∃ i ∈ ω, rd_entry0_sat_l(r,i,f) ∧
    ((x ∈ C ∧ rd_entry0_sat_l(x,i,g)) ∨ (x = u ∧
      ¬ (∃ y ∈ C, rd_entry0_sat_l(y,i,g))))⟫ using I
  case value =>
    intro r hr
    obtain ⟨i,iω,ri⟩ := fF.2.2 r hr
    by_cases has : ∃ y, M.mem y C ∧ M.PairMember I y i g
    · obtain ⟨x,hx,xi⟩ := has
      refine ⟨x,hx,⟨i,iω,ri,.inl ⟨hx,xi⟩⟩,?_⟩
      rintro y ⟨j,_,rj,h⟩
      have eq := fF.1.2 r i j ri rj
      subst j
      exact h.elim (fun hy => gI.2 x y i xi hy.2) (fun no => (no.2 ⟨x,hx,xi⟩).elim)
    · refine ⟨u,hu,⟨i,iω,ri,.inr ⟨rfl,has⟩⟩,?_⟩
      rintro y ⟨j,_,rj,h⟩
      have eq := fF.1.2 r i j ri rj
      subst j
      exact h.elim (fun hy => (has ⟨y,hy⟩).elim) (fun a => a.1.symm)
  refine ⟨h,hF,fun x hx => ?_⟩
  obtain ⟨i,iω,xi⟩ := gI.1.2.2 x hx
  obtain ⟨r,rR,ri⟩ := fO i iω
  exact ⟨r,rR,(read r x).mpr ⟨rR,i,iω,ri,.inl ⟨hx,xi⟩⟩⟩

private set_predicate RealAssignments_d / realAssignments_m (f p s) in M :=
  ⟪∀ j y, rd_entry0_sat_l(j,y,s) ↔ (∃ r, rd_entry0_sat_l(j,r,p) ∧ rd_entry0_sat_l(r,y,f))⟫

variable (J : kpair_convention_l.Interpretation M) in
private set_predicate PackedSkolem_d / packedSkolem_m (ω R S F c X u f d x) in M using J :=
  ⟪∃ a i p n r l w v s, kpair0_sat_l(l,a,i) ∧ kpair0_sat_l(w,n,r) ∧ kpair0_sat_l(v,p,w) ∧
    kpair0_sat_l(d,l,v) ∧ Formula.satisfies_isRelation_iff(s) ∧
    RealAssignments_d(f,p,s) ∧ RealSkolemValue_d(ω,R,S,F,c,X,u,a,i,s,n,r,x)⟫

private theorem packedSkolem_read {ω R S F c X u f d a i p n r l w v s y : M.Domain}
    (hl : KPair_d M l a i) (hw : KPair_d M w n r) (hv : KPair_d M v p w) (hd : KPair_d M d l v)
    (rel : M.IsSetRelation I s) (asg : RealAssignments_d f p s) :
    PackedSkolem_d I ω R S F c X u f d y ↔ RealSkolemValue_d I ω R S F c X u a i s n r y := by
  constructor
  · rintro ⟨a',i',p',n',r',l',w',v',s',hl',hw',hv',hd',rel',asg',hy⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M hd hd'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M hl hl'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M hv hv'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M hw hw'
    have eq := rel.eq_of_pairMember_iff Z.1 rel' fun j y => (asg j y).trans (asg' j y).symm
    subst s'
    exact hy
  · exact fun hy => ⟨a,i,p,n,r,l,w,v,s,hl,hw,hv,hd,rel,asg,hy⟩

private theorem real_chart_assignment {R X f p n : M.Domain}
    (fF : M.IsSetFunctionFromTo I f R X)
    (pF : M.IsSetFunctionFromTo I p n R) :
    ∃ s, M.IsSetFunctionFromTo I s n X ∧ RealAssignments_d f p s := by
  obtainₛ s,sF,read := ⟪f ∘ p⟫ via pF,fF
  refine ⟨s,sF,fun j y => (read j y).trans ?_⟩
  exact ⟨And.right,fun h => ⟨h.elim fun r h => pF.input_mem_of_pairMember h.1,h⟩⟩

/-- One collection of all actual internal formula labels, real parameter
tapes, and real witness attempts is real-surjected. -/
theorem real_skolem_attempt_pool {ω R C E : M.Domain}
    (real : Baire_d I ω R)
    (codes : Scode_d I ω C) (Cne : ∃ x, M.mem x C) (seqs : Fseq_space_d I ω R E) :
    ∃ L W V D, M.IsCartesianProduct I L C ω ∧ M.IsCartesianProduct I W ω R ∧
      M.IsCartesianProduct I V E W ∧ M.IsCartesianProduct I D L V ∧ SkCover Z R D := by
  obtainₛ L,hL := ⟪C × ω⟫ using I
  obtainₛ W,hW := ⟪ω × R⟫ using I
  obtainₛ V,hV := ⟪E × W⟫ using I
  obtainₛ D,hD := ⟪L × V⟫ using I
  obtain ⟨id,idF,idO⟩ := ZF.exists_identityBijection Z I R
  have r := show SkCover Z R R from ⟨id,idF.1,idO⟩
  have w := real_chart_omega Z real
  have c := real_chart_of_countable Z real (scode_countable_l I Z real.1 codes) Cne
  have e := finite_real_sequences_surj Z real seqs
  exact ⟨L,W,V,D,hL,hW,hV,hD,
    real_chart_product Z real hD (real_chart_product Z real hL c w)
      (real_chart_product Z real hV e (real_chart_product Z real hW w r))⟩

variable (J₀ : kpair_convention_l.Interpretation M) in
private set_predicate RealSkolemStep_d / realSkolemStep_m (ω R S F c X u J b l f t x) in M using J₀ :=
  ⟪∃ p ∈ R, ∃ q ∈ R, Rp_d(J,p,q,t) ∧
    ((Formula.satisfies_extensionalEq_iff_eq(p,b) ∧ rd_entry0_sat_l(q,x,f)) ∨
      ((¬ Formula.satisfies_extensionalEq_iff_eq(p,b)) ∧ ∃ d, rd_entry0_sat_l(q,d,l) ∧
      PackedSkolem_d(ω,R,S,F,c,X,u,f,d,x)))⟫

private theorem real_skolem_step {ω R S F c X u J b L W V D C E l f : M.Domain}
    (real : Baire_d I ω R) (np : Npair_d I ω J)
    (uX : M.mem u X) (hL : M.IsCartesianProduct I L C ω) (hW : M.IsCartesianProduct I W ω R)
    (hV : M.IsCartesianProduct I V E W) (hD : M.IsCartesianProduct I D L V)
    (seq : Fseq_space_d I ω R E)
    (lF : M.IsSetFunctionFromTo I l R D)
    (fF : M.IsSetFunctionFromTo I f R X) :
    ∃ g, M.IsSetFunctionFromTo I g R X ∧ ∀ t x,
      M.PairMember I t x g ↔ M.mem t R ∧ RealSkolemStep_d I ω R S F c X u J b l f t x := by
  have packed d (hd : M.mem d D) : ∃ x, M.mem x X ∧ PackedSkolem_d I ω R S F c X u f d x ∧
      ∀ y, PackedSkolem_d I ω R S F c X u f d y → x = y := by
    obtain ⟨k,kL,v,vV,dk⟩ := (hD d).mp hd
    obtain ⟨p,pE,w,wW,hvp⟩ := (hV v).mp vV
    obtain ⟨n,_,r,_,hwn⟩ := (hW w).mp wW
    obtain ⟨a,_,i,_,hka⟩ := (hL k).mp kL
    obtain ⟨m,_,pF⟩ := (seq p).mp pE
    obtain ⟨s,sF,asg⟩ := real_chart_assignment Z fF pF
    obtain ⟨x,xX,value,unique⟩ := real_skolem_value_total Z (S := S) (F := F) (c := c) (a := a) (i := i) (s := s)
      (n := n) (r := r) real uX
    have law y := packedSkolem_read Z (ω := ω) (R := R) (S := S) (F := F) (c := c) (X := X) (u := u) (y := y) hka hwn hvp dk sF.1.1 asg
    exact ⟨x,xX,(law x).mpr value,fun y hy => unique y ((law y).mp hy)⟩
  obtainₛ (point) g,gF,read := ⟪t ∈ R ↦ x ∈ X |
    realSkolemStep_sat_l(ω,R,S,F,c,X,u,J,b,l,f,t,x)⟫ using I
  case value =>
    intro t ht
    obtain ⟨p,q,pF,qF,pr⟩ := rp_decode_l I Z np ((real.2 t).mp ht)
    have hp := (real.2 p).mpr pF
    have hq := (real.2 q).mpr qF
    by_cases pp : p = b
    · obtain ⟨x,hx,qx⟩ := fF.2.2 q hq
      refine ⟨x,hx,⟨p,hp,q,hq,pr,.inl ⟨pp,qx⟩⟩,?_⟩
      rintro y ⟨p',hp',q',hq',pr',law⟩
      obtain ⟨rfl,rfl⟩ := real_pair_chart_uniqueness Z real np hp hq hp' hq' pr pr'
      exact law.elim (fun h => fF.1.2 q x y qx h.2) (fun h => (h.1 pp).elim)
    · obtain ⟨d,hd,qd⟩ := lF.2.2 q hq
      obtain ⟨x,hx,atD,unique⟩ := packed d hd
      refine ⟨x,hx,⟨p,hp,q,hq,pr,.inr ⟨pp,d,qd,atD⟩⟩,?_⟩
      rintro y ⟨p',hp',q',hq',pr',law | law⟩
      · obtain ⟨rfl,rfl⟩ := real_pair_chart_uniqueness Z real np hp hq hp' hq' pr pr'
        exact (pp law.1).elim
      · obtain ⟨rfl,rfl⟩ := real_pair_chart_uniqueness Z real np hp hq hp' hq' pr pr'
        obtain ⟨_,d',qd',atD'⟩ := law
        have eq := lF.1.2 q d d' qd qd'
        subst d'
        exact unique y atD'
  exact ⟨g,gF,read⟩

private theorem real_skolem_step_includes {ω R S F c X u J b l f g r x : M.Domain}
    (real : Baire_d I ω R) (np : Npair_d I ω J) (bR : M.mem b R)
    (read : ∀ t x, M.PairMember I t x g ↔ M.mem t R ∧ RealSkolemStep_d I ω R S F c X u J b l f t x)
    (rR : M.mem r R) (rx : M.PairMember I r x f) : ∃ t, M.mem t R ∧ M.PairMember I t x g := by
  obtain ⟨t,tF,br⟩ := rp_exists_l I Z np ((real.2 b).mp bR) ((real.2 r).mp rR)
  have tR := (real.2 t).mpr tF
  exact ⟨t,tR,(read t x).mpr ⟨tR,b,bR,r,rR,br,.inl ⟨rfl,rx⟩⟩⟩

private theorem real_skolem_step_adjoins {ω R S F c X u J b b' L W V D C E l f g N a i m s : M.Domain}
    (real : Baire_d I ω R) (np : Npair_d I ω J) (b'R : M.mem b' R) (ne : b' ≠ b)
    (tr : M.TransitiveSet S) (fSF : M.IsSetFunctionFromTo I F R S) (fSO : M.IsSetSurjectiveOnto I F R S)
    (hL : M.IsCartesianProduct I L C ω) (hW : M.IsCartesianProduct I W ω R)
    (hV : M.IsCartesianProduct I V E W) (hD : M.IsCartesianProduct I D L V)
    (seq : Fseq_space_d I ω R E)
    (lO : M.IsSetSurjectiveOnto I l R D) (fF : M.IsSetFunctionFromTo I f R X)
    (read : ∀ t x, M.PairMember I t x g ↔ M.mem t R ∧ RealSkolemStep_d I ω R S F c X u J b l f t x)
    (xL : ∀ x, M.mem x X → La_d S x)
    (fO : M.IsSetSurjectiveOnto I f R N)
    (aC : M.mem a C) (iω : M.mem i ω) (mω : M.mem m ω) (sF : M.IsSetFunctionFromTo I s m N)
    (has : ∃ x, M.mem x X ∧ Ssk_wit_d I ω c X u a i s x) :
    ∃ x t, M.mem x X ∧ M.mem t R ∧ M.PairMember I t x g ∧ Ssk_wit_d I ω c X u a i s x := by
  obtain ⟨p,pF,lift⟩ := ZF.fseq_lift_l I Z real.1 fO mω sF
  have asg : RealAssignments_d f p s := by
    intro j y
    constructor
    · intro jy
      obtain ⟨r,_,jr⟩ := pF.2.2 j (sF.input_mem_of_pairMember jy)
      exact ⟨r,jr,lift j r y jr jy⟩
    · rintro ⟨r,jr,ry⟩
      obtain ⟨z,_,jz⟩ := sF.2.2 j (pF.input_mem_of_pairMember jr)
      have eq := fF.1.2 r y z ry (lift j r z jr jz)
      exact eq ▸ jz
  obtain ⟨n,r,x,nω,rR,xX,xw,xHit⟩ := real_skolem_hit_exists Z real tr fSF fSO xL has
  obtain ⟨k,hk⟩ := I.total a i
  obtain ⟨w,hw⟩ := I.total n r
  obtain ⟨v,hv⟩ := I.total p w
  obtain ⟨d,hd⟩ := I.total k v
  have dD := (hD d).mpr ⟨k,(hL k).mpr ⟨a,aC,i,iω,hk⟩,v,(hV v).mpr
    ⟨p,(seq p).mpr ⟨m,mω,pF⟩,w,(hW w).mpr ⟨n,nω,r,rR,hw⟩,hv⟩,hd⟩
  obtain ⟨z,zR,zd⟩ := lO d dD
  obtain ⟨t,tF,br⟩ := rp_exists_l I Z np ((real.2 b').mp b'R) ((real.2 z).mp zR)
  have tR := (real.2 t).mpr tF
  exact ⟨x,t,xX,tR,(read t x).mpr
    ⟨tR,b',b'R,z,zR,br,.inr ⟨ne,d,zd,
      (packedSkolem_read Z hk hw hv hd sF.1.1 asg).mpr (.inl xHit)⟩⟩,xw⟩

private set_predicate RealHullStageHit_d / realHullStageHit_m (R H Q i x) in M :=
  ⟪∃ f ∈ H, ∃ r ∈ R, rd_entry0_sat_l(i,f,Q) ∧ rd_entry0_sat_l(r,x,f)⟫

/-- An actual internal ZF elementary hull with an actual real
surjection. Unlike ZFC Skolem uniformization, no arbitrary witness is
chosen from any reals-indexed family of nonempty sets. -/
theorem real_elementary_hull_surj {ω R S F c X relation C A u : M.Domain}
    (real : Baire_d I ω R) (tr : M.TransitiveSet S)
    (fSF : M.IsSetFunctionFromTo I F R S) (fSO : M.IsSetSurjectiveOnto I F R S)
    (model : Smdl_d I c X relation) (codes : Scode_d I ω C) (cne : ∃ x, M.mem x C)
    (xL : ∀ x, M.mem x X → La_d S x)
    (sub : M.MemberSubset A X) (uA : M.mem u A) (aCover : SkCover Z R A) :
    ∃ N d relN, M.MemberSubset A N ∧ SkCover Z R N ∧
      Ssub_d I c d X relation N relN ∧ Selem_d I ω c d := by
  obtain ⟨f,fF,fO⟩ := aCover
  obtain ⟨e,he,eω⟩ := real.1.1.1
  obtain ⟨J,np⟩ := npair_exists_l I Z real.1
  obtain ⟨b,bR,b',b'R,ne⟩ := UltimateL.Intro.Remark44.distinct Z real
  obtain ⟨E,seq⟩ := ZF.fseq_space_exists_l I Z real.1 R
  obtain ⟨L,W,V,D,hL,hW,hV,hD,l,lF,lO⟩ := real_skolem_attempt_pool Z real codes cne seq
  obtain ⟨H,hH⟩ := ZF.exists_functionSpace Z I R X
  have fH : M.mem f H := (hH f).mpr (fF.mono_target_l I sub)
  have uX := sub u uA
  obtainₛ (point) K,kF,krule := ⟪s ∈ H ↦ t ∈ H | Formula.satisfies_isRelation_iff(t) ∧
    (∀ r x, rd_entry0_sat_l(r,x,t) ↔ r ∈ R ∧ realSkolemStep_sat_l(ω,R,S,F,c,X,u,J,b,l,s,r,x))⟫ using I
  case value =>
    intro s hs
    obtain ⟨t,tF,rule⟩ := real_skolem_step Z (S := S) (F := F) (c := c) (b := b)
      real np uX hL hW hV hD seq lF ((hH s).mp hs)
    exact ⟨t,(hH t).mpr tF,⟨tF.1.1,rule⟩,fun y hy =>
      tF.1.1.eq_of_pairMember_iff Z.1 hy.1 (fun i x => (rule i x).trans (hy.2 i x).symm)⟩
  obtain ⟨Q,qF,qzero,qsucc⟩ := ZFC.iterate_l I Z real.1 kF fH
  have next {i j g h : M.Domain}
      (suc : M.SuccessorOf j i) (gi : M.PairMember I i g Q) (hj : M.PairMember I j h Q) :=
    ((krule g h).mp (qsucc i j g h suc gi hj)).2.2
  have inc {i j x : M.Domain} (jω : M.mem j ω) (suc : M.SuccessorOf j i)
      (old : RealHullStageHit_d R H Q i x) : RealHullStageHit_d R H Q j x := by
    obtain ⟨g,gh,p,pR,ig,px⟩ := old
    obtain ⟨h,hh,jh⟩ := qF.2.2 j jω
    obtain ⟨r,rR,rx⟩ := real_skolem_step_includes Z real np bR (next suc ig jh) pR px
    exact ⟨h,hh,r,rR,jh,rx⟩
  have pers : ∀ j, M.mem j ω → ∀ i, M.mem i j →
      ∀ x, M.mem x X → RealHullStageHit_d R H Q i x → RealHullStageHit_d R H Q j x := by
    apply real.1.induction (fun j => ∀ i, M.mem i j →
      ∀ x, M.mem x X → RealHullStageHit_d R H Q i x → RealHullStageHit_d R H Q j x)
    · obtainₛ U,hU := ⟪j ∈ ω | ∀ i ∈ j, ∀ x ∈ X,
        realHullStageHit_sat_l(R,H,Q,i,x) → realHullStageHit_sat_l(R,H,Q,j,x)⟫ using I
      exact ⟨U,hU⟩
    · intro e' he' i hi
      exact (he' i hi).elim
    · intro i iω ih j suc k hk x xX hit
      obtain ⟨j',sj',j'ω⟩ := real.1.1.2 i iω
      have jω : M.mem j ω := (Z.1.eq_of_same_members j' j (fun v => (sj' v).trans (suc v).symm)) ▸ j'ω
      rcases (suc k).mp hk with ki | same
      · exact inc jω suc (ih k ki x xX hit)
      · exact inc jω suc ((Z.1.eq_of_same_members k i same) ▸ hit)
  obtainₛ N,nHit := ⟪x ∈ X | ∃ i ∈ ω, realHullStageHit_sat_l(R,H,Q,i,x)⟫ using I
  have subN : M.MemberSubset N X := fun x hx => ((nHit x).mp hx).1
  have intoN : M.MemberSubset A N := by
    intro x hx
    obtain ⟨r,rR,rx⟩ := fO x hx
    exact (nHit x).mpr ⟨sub x hx,e,eω,f,fH,r,rR,qzero e he,rx⟩
  have finiteStage {m s : M.Domain} (mω : M.mem m ω)
      (sf : M.IsSetFunctionFromTo I s m N) : ∃ j, M.mem j ω ∧
        ∀ p x, M.PairMember I p x s → RealHullStageHit_d R H Q j x := by
    let ord := real.1.isOrdinal (ZF.modelsKP Z)
    obtainₛ U, ran, k, kF, kread := ⟪p ∈ m ↦ i | i ∈ ω ∧
      ∃ x ∈ N, rd_entry0_sat_l(p,x,s) ∧ realHullStageHit_sat_l(R,H,Q,i,x) ∧
        ∀ j ∈ i, ¬ realHullStageHit_sat_l(R,H,Q,j,x)⟫ using I
    case total =>
      intro p hp
      obtain ⟨x,xN,px⟩ := sf.2.2 p hp
      obtainₛ B, hB := ⟪j ∈ ω | realHullStageHit_sat_l(R,H,Q,j,x)⟫
      obtain ⟨_,i,iω,ix⟩ := (nHit x).mp xN
      obtain ⟨k,kB,lk⟩ := ord.wellOrder.least B (fun j hj => ((hB j).mp hj).1)
        ⟨i,(hB i).mpr ⟨iω,ix⟩⟩
      obtain ⟨kω,kx⟩ := (hB k).mp kB
      refine ⟨k,kω,x,xN,px,kx,fun j jk jx => ?_⟩
      have jB := (hB j).mpr ⟨ord.transitive k kω j jk,jx⟩
      rcases lk j jB with same | lt
      · exact ord.wellOrder.linear.irrefl k kω ((Z.1.eq_of_same_members k j same) ▸ jk)
      · exact (ord.mem kω).wellOrder.linear.irrefl j jk
          (ord.wellOrder.linear.trans j (ord.transitive k kω j jk) k kω j
            (ord.transitive k kω j jk) jk lt)
    case unique =>
      rintro p _ i j ⟨iω,x,_,px,ix,mini⟩ ⟨jω,y,_,py,jy,minj⟩
      have eq := sf.1.2 p x y px py
      subst y
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (ord.mem iω) (ord.mem jω) with eq | lt | gt
      · exact eq
      · exact (minj i lt ix).elim
      · exact (mini j gt jy).elim
    have uω : M.MemberSubset U ω := fun i hi => ((ran i).mp hi).elim fun _ h => h.2.1
    have kO : M.IsSetSurjectiveOnto I k m U := fun i hi =>
      ((ran i).mp hi).imp fun p hp => ⟨hp.1,(kread p i).mpr hp⟩
    obtain ⟨id,idF,_⟩ := ZF.exists_identityBijection Z I m
    have fm : Finite_d I ω m := ⟨m,mω,id,idF⟩
    obtain ⟨j,jω,jU⟩ := ZF.finite_nat_bound_l I Z real.1
      (ZF.finite_image_l I Z real.1 fm kF kO) uω
    refine ⟨j,jω,fun p x px => ?_⟩
    obtain ⟨i,iU,pi⟩ := kF.2.2 p (sf.input_mem_of_pairMember px)
    obtain ⟨_,_,y,_,py,iy,_⟩ := (kread p i).mp pi
    have eq := sf.1.2 p x y px py
    exact pers j jω i (jU i iU) x (subN x (sf.output_mem_of_pairMember px)) (eq ▸ iy)
  have hull : Ssk_closed_d I ω c X u C N := by
    intro a i m s aC iω mω sF has
    obtain ⟨j,jω,js⟩ := finiteStage mω sF
    obtain ⟨g,gH,jg⟩ := qF.2.2 j jω
    obtainₛ U, ran := ⟪ranₛ(g)⟫ via ((hH g).mp gH)
    have gO : M.IsSetSurjectiveOnto I g R U := fun x hx =>
      ((ran x).mp hx).imp fun r rx => ⟨((hH g).mp gH).input_mem_of_pairMember rx,rx⟩
    have ms : M.IsSetFunctionFromTo I s m U := ⟨sF.1,sF.2.1,fun j' j'm => by
      obtain ⟨x,_,jx⟩ := sF.2.2 j' j'm
      obtain ⟨g',_,r,_,jg',rx⟩ := js j' x jx
      have eq := qF.1.2 j g g' jg jg'
      subst g'
      exact ⟨x,(ran x).mpr ⟨r,rx⟩,jx⟩⟩
    obtain ⟨k,suc,kω⟩ := real.1.1.2 j jω
    obtain ⟨h,hH',kh⟩ := qF.2.2 k kω
    obtain ⟨x,r,xX,rR,rx,xw⟩ := real_skolem_step_adjoins Z real np b'R ne.symm tr fSF fSO
      hL hW hV hD seq lO ((hH g).mp gH) (next suc jg kh) xL gO aC iω mω ms has
    exact ⟨x,(nHit x).mpr ⟨xX,k,kω,h,hH',r,rR,kh,rx⟩,xw⟩
  obtain ⟨d,relN,emb,el⟩ := selem_of_skolem_l I Z real.1 model codes subN (intoN u uA) hull
  obtainₛ (point) g,gF,read := ⟪t ∈ R ↦ x ∈ N | ∃ p ∈ R, ∃ q ∈ R, ∃ i ∈ ω, ∃ h ∈ H,
    Rp_d(J,p,q,t) ∧ rd_entry0_sat_l(e,i,p) ∧ rd_entry0_sat_l(i,h,Q) ∧ rd_entry0_sat_l(q,x,h)⟫ using I
  case value =>
    intro t ht
    obtain ⟨p,q,pF,qReal,pq⟩ := rp_decode_l I Z np ((real.2 t).mp ht)
    have pR := (real.2 p).mpr pF
    have qR := (real.2 q).mpr qReal
    obtain ⟨i,iω,pi⟩ := pF.2.2 e eω
    obtain ⟨h,hH',ih⟩ := qF.2.2 i iω
    have hf := (hH h).mp hH'
    obtain ⟨x,xX,qx⟩ := hf.2.2 q qR
    refine ⟨x,(nHit x).mpr ⟨xX,i,iω,h,hH',q,qR,ih,qx⟩,
      ⟨p,pR,q,qR,i,iω,h,hH',pq,pi,ih,qx⟩,?_⟩
    rintro x' ⟨p',pr',q',qr',i',_,h',_,pq',pi',ih',qx'⟩
    obtain ⟨rfl,rfl⟩ := real_pair_chart_uniqueness Z real np pR qR pr' qr' pq pq'
    have ie := pF.1.2 e i i' pi pi'
    subst i'
    have heq := qF.1.2 i h h' ih ih'
    subst h'
    exact hf.1.2 q x x' qx qx'
  have cover : SkCover Z R N := by
    refine ⟨g,gF,fun x xN => ?_⟩
    obtain ⟨_,i,iω,h,hH',q,qR,ih,qx⟩ := (nHit x).mp xN
    obtain ⟨p,pF,pr⟩ := ZF.exists_constantFunction Z I (source := ω) iω
    obtain ⟨t,tF,pq⟩ := rp_exists_l I Z np pF ((real.2 q).mp qR)
    have tR := (real.2 t).mpr tF
    exact ⟨t,tR,(read t x).mpr ⟨tR,p,(real.2 p).mpr pF,q,qR,i,iω,h,hH',pq,(pr e i).mpr ⟨eω,rfl⟩,ih,qx⟩⟩
  exact ⟨N,d,relN,intoN,cover,emb,el⟩

end UltimateL.Intro.Remark44.Bounded

