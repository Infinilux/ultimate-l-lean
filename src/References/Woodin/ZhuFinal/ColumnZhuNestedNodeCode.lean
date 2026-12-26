import ColumnZhuMaximalAugment
import UBDerivedHomNodeCode
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro.WeakCollapse
variable {M N:Structure.{0}} (Z:M.Models ZF)(ZN:N.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)
set_option maxHeartbeats 5000000

set_predicate ZhuNestedLetter / zhuNestedLetter_m (x c) in M using I :=
  ⟪∃n q r p d l a b,kpair_sat_l(x,n,q)∧kpair_sat_l(q,r,p)∧kpair_sat_l(p,d,l)∧
      oc_pair_sat_l(d,l,a)∧oc_pair_sat_l(r,a,b)∧oc_pair_sat_l(n,b,c)⟫
set_predicate ZhuNestedNode / zhuNestedNode_m (w s c) in M using Z,I,Z.1 :=
  ⟪∃h,oc_seq_sat_l(w,h,c)∧
    (∀i x,entry_sat_l(i,x,s)→∃a,entry_sat_l(i,a,h)∧ZhuNestedLetter(x,a))∧
    (∀i a,entry_sat_l(i,a,h)→∃x,entry_sat_l(i,x,s)∧ZhuNestedLetter(x,a))⟫
set_predicate ZhuNestedEntry / zhuNestedEntry_m (s i a) in M using Z,I,Z.1 :=
  ⟪∃x,entry_sat_l(i,x,s)∧ZhuNestedLetter(x,a)⟫

include Z in
theorem zhu_nested_letter_unique {x a b:M.Domain}
    (h:ZhuNestedLetter Z x a)(k:ZhuNestedLetter Z x b):a=b:=by
  obtain ⟨n,q,r,p,d,l,u,v,xn,qr,pd,dl,ru,nv⟩:=h
  obtain ⟨n',q',r',p',d',l',u',v',xn',qr',pd',dl',ru',nv'⟩:=k
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M xn xn'
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M qr qr'
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M pd pd'
  obtain rfl:=oc_pair_unique_l I Z dl dl'
  obtain rfl:=oc_pair_unique_l I Z ru ru'
  exact oc_pair_unique_l I Z nv nv'

include Z in
theorem zhu_nested_letter_injective {x y a:M.Domain}
    (h:ZhuNestedLetter Z x a)(k:ZhuNestedLetter Z y a):x=y:=by
  obtain ⟨n,q,r,p,d,l,u,v,xn,qr,pd,dl,ru,nv⟩:=h
  obtain ⟨n',q',r',p',d',l',u',v',xn',qr',pd',dl',ru',nv'⟩:=k
  obtain ⟨rfl,rfl⟩:=oc_pair_injective_l I Z nv nv'
  obtain ⟨rfl,rfl⟩:=oc_pair_injective_l I Z ru ru'
  obtain ⟨rfl,rfl⟩:=oc_pair_injective_l I Z dl dl'
  obtain rfl:=kpair_unique_l M Z.1 pd pd'
  obtain rfl:=kpair_unique_l M Z.1 qr qr'
  exact kpair_unique_l M Z.1 xn xn'

include Z in
theorem zhu_nested_letter_ord {x a:M.Domain}(h:ZhuNestedLetter Z x a):M.IsOrdinal a:=by
  obtain ⟨n,q,r,p,d,l,u,v,xn,qr,pd,dl,ru,nv⟩:=h
  exact (oc_pair_types_l I Z nv).2.2

include Z in
theorem zhu_nested_node_exists {w Ω P Q Y F s:M.Domain}(hw:M.IsOmega w)(oΩ:M.IsOrdinal Ω)
    (pp:M.IsCartesianProduct I P w Ω)(qp:M.IsCartesianProduct I Q w P)(pair:M.IsCartesianProduct I Y w Q)(space:Fseq_space_d I w Y F)(hs:M.mem s F):
    ∃ c,ZhuNestedNode Z w s c:=by
  obtain ⟨n,nw,sf⟩:=(space s).mp hs
  let ρ:Env M 1:=⟨fun _=>s,fun _=>s⟩
  let φ:BinarySchema 1:={code:=closedₛ zhuNestedEntry_m (.bound 2) (.bound 1) .newest}
  have sat i a:φ.denote ρ i a↔∃ x,Entry_d M i x s∧ZhuNestedLetter Z x a:=by
    simp only [φ,schema_eval]
    exact zhuNestedEntry_sat_l Z _ _ _ _
  have tot i (hi:M.mem i n):∃ a,φ.denote ρ i a:=by
    obtain ⟨x,xY,ix⟩:=sf.2.2 i hi
    obtain ⟨n,nw,q,qQ,nq⟩:=(pair x).mp xY
    obtain ⟨r,rw,p,pP,rp⟩:=(qp q).mp qQ
    obtain ⟨d,dw,l,lΩ,dl⟩:=(pp p).mp pP
    have ow:=hw.isOrdinal (ZF.modelsKP Z)
    obtain ⟨a,da⟩:=oc_pair_exists_l I Z (ow.mem dw) (oΩ.mem lΩ)
    obtain ⟨b,rb⟩:=oc_pair_exists_l I Z (ow.mem rw) ((oc_pair_types_l I Z da).2.2)
    obtain ⟨c,nc⟩:=oc_pair_exists_l I Z (ow.mem nw) ((oc_pair_types_l I Z rb).2.2)
    exact ⟨c,(sat i c).mpr ⟨x,ix,n,q,r,p,d,l,a,b,nq,rp,dl,da,rb,nc⟩⟩
  have uniq i (_:M.mem i n) a b (ha:φ.denote ρ i a)(hb:φ.denote ρ i b):a=b:=by
    obtain ⟨x,ix,xa⟩:=(sat i a).mp ha
    obtain ⟨y,iy,yb⟩:=(sat i b).mp hb
    have eq:=sf.1.2 i x y ix iy
    exact zhu_nested_letter_unique Z xa (eq.symm ▸ yb)
  obtain ⟨A,read⟩:=ZF.exists_functionalImageOn Z φ ρ n tot uniq
  obtain ⟨h,hf,hr⟩:=ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := n) (target := A) tot uniq
    (fun i a hi ha => (read a).mpr ⟨i,hi,ha⟩)
  have hfO:M.IsOrdinalValuedSequence I h n:=
    ⟨⟨hw.members_areOrdinals (ZF.modelsKP Z) n nw,hf.1,hf.2.1⟩,fun i _ a ia=>by
      obtain ⟨x,ix,ca⟩:=(sat i a).mp ((hr i a).mp ia).2
      exact zhu_nested_letter_ord Z ca⟩
  obtain ⟨c,cc⟩:=oc_seq_exists_l I Z nw hfO
  refine ⟨c,h,cc,?_,?_⟩
  · intro i x ix
    have inn:=sf.input_mem_of_pairMember ix
    obtain ⟨a,_,ia⟩:=hf.2.2 i inn
    obtain ⟨y,iy,ya⟩:=(sat i a).mp ((hr i a).mp ia).2
    exact ⟨a,ia,(sf.1.2 i y x iy ix) ▸ ya⟩
  · intro i a ia
    exact (sat i a).mp ((hr i a).mp ia).2

include Z in
theorem zhu_nested_node_unique {w s a b:M.Domain}(_hw:M.IsOmega w)
    (h:ZhuNestedNode Z w s a)(k:ZhuNestedNode Z w s b):a=b:=by
  obtain ⟨F,ca,fa,af⟩:=h
  obtain ⟨n,b,nw,hf,fold,pc⟩:=ca
  have ca:Oc_seq_d I w F _:=⟨n,b,nw,hf,fold,pc⟩
  obtain ⟨G,cb,ga,ag⟩:=k
  obtain ⟨m,d,mw,hg,fold',pc'⟩:=cb
  have cb:Oc_seq_d I w G _:=⟨m,d,mw,hg,fold',pc'⟩
  have eq:F=G:=by
    apply hf.1.2.1.1.eq_of_pairMember_iff Z.1 hg.1.2.1.1
    intro i x
    constructor
    · intro ix
      obtain ⟨s',is,sa⟩:=af i x ix
      obtain ⟨y,iy,sy⟩:=ga i s' is
      exact (zhu_nested_letter_unique Z sa sy).symm ▸ iy
    · intro ix
      obtain ⟨s',is,sa⟩:=ag i x ix
      obtain ⟨y,iy,sy⟩:=fa i s' is
      exact (zhu_nested_letter_unique Z sa sy).symm ▸ iy
  exact oc_seq_unique_l I Z ca (eq.symm ▸ cb)

include Z in
theorem zhu_nested_node_injective {w s t a:M.Domain}(hw:M.IsOmega w)
    (fs:M.IsSetFunction I s)(ft:M.IsSetFunction I t)
    (h:ZhuNestedNode Z w s a)(k:ZhuNestedNode Z w t a):s=t:=by
  obtain ⟨F,ca,fa,af⟩:=h
  obtain ⟨n,b,nw,hf,fold,pc⟩:=ca
  have ca:Oc_seq_d I w F _:=⟨n,b,nw,hf,fold,pc⟩
  obtain ⟨G,cb,ga,ag⟩:=k
  obtain ⟨m,d,mw,hg,fold',pc'⟩:=cb
  have cb:Oc_seq_d I w G _:=⟨m,d,mw,hg,fold',pc'⟩
  have eq:=oc_seq_injective_l I Z hw ca cb
  subst G
  apply fs.1.eq_of_pairMember_iff Z.1 ft.1
  intro i x
  constructor
  · intro ix
    obtain ⟨a,ia,xa⟩:=fa i x ix
    obtain ⟨y,iy,ya⟩:=ag i a ia
    exact (zhu_nested_letter_injective Z xa ya).symm ▸ iy
  · intro ix
    obtain ⟨a,ia,xa⟩:=ga i x ix
    obtain ⟨y,iy,ya⟩:=af i a ia
    exact (zhu_nested_letter_injective Z xa ya).symm ▸ iy

include Z ZN in
theorem zhu_nested_node_image (e:FullMap M N){w s c:M.Domain}(hw:M.IsOmega w)
    (h:ZhuNestedNode Z w s c):ZhuNestedNode ZN (e.map w) (e.map s) (e.map c):=by
  obtain ⟨F,ca,fa,af⟩:=h
  have letter {x a:M.Domain} (l:ZhuNestedLetter Z x a):ZhuNestedLetter ZN (e.map x) (e.map a):=by
    obtain ⟨n,q,r,p,d,v,a,b,nq,rp,dv,da,ra,nb⟩:=l
    exact ⟨e.map n,e.map q,e.map r,e.map p,e.map d,e.map v,e.map a,e.map b,
      image_kpair_l e.map e.full nq,image_kpair_l e.map e.full rp,image_kpair_l e.map e.full dv,
      oc_pair_image_l Z ZN e.map e.inj e.full da,oc_pair_image_l Z ZN e.map e.inj e.full ra,
      oc_pair_image_l Z ZN e.map e.inj e.full nb⟩
  refine ⟨e.map F,oc_seq_image_l Z ZN e.map e.inj e.full hw ca,?_,?_⟩
  · intro i x ix
    obtain ⟨a,b,ab,rfl,rfl⟩:=image_entry_pull_l (ZF.modelsKP Z) ZN.1 e.map e.inj e.full ix
    obtain ⟨c,ac,bc⟩:=fa a b ab
    obtain ⟨p,cp,ps⟩:=ac
    exact ⟨e.map c,⟨e.map p,image_kpair_l e.map e.full cp,e.mem.mpr ps⟩,letter bc⟩
  · intro i a ia
    obtain ⟨b,c,bc,rfl,rfl⟩:=image_entry_pull_l (ZF.modelsKP Z) ZN.1 e.map e.inj e.full ia
    obtain ⟨x,bx,xc⟩:=af b c bc
    obtain ⟨p,bp,ps⟩:=bx
    exact ⟨e.map x,⟨e.map p,image_kpair_l e.map e.full bp,e.mem.mpr ps⟩,letter xc⟩
#print axioms zhu_nested_node_exists
#print axioms zhu_nested_node_unique
#print axioms zhu_nested_node_injective
#print axioms zhu_nested_node_image
end UltimateL.RouteCol
