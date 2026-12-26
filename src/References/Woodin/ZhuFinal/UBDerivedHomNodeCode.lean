import UBDerivedHomForcePair
import YesMetaZFC.Model.SetTheory.Images.OrdinalSequenceImage
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.WeakCollapse UltimateL.RouteCol
variable {M N:Structure.{0}} (Z:M.Models ZF)(ZN:N.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)
set_option maxHeartbeats 5000000

set_predicate VpHomLetter / vp_hom_letter_m (x c) in M using I :=
  ⟪∃ a b,kpair_sat_l(x,a,b)∧oc_pair_sat_l(a,b,c)⟫

set_predicate VpHomNode / vp_hom_node_m (w s c) in M using I, Z.1 :=
  ⟪∃ h, oc_seq_sat_l(w,h,c) ∧
     (∀ i x,entry_sat_l(i,x,s)→∃ a,entry_sat_l(i,a,h)∧(∃ u v,kpair_sat_l(x,u,v)∧oc_pair_sat_l(u,v,a))) ∧
     (∀ i a,entry_sat_l(i,a,h)→∃ x,entry_sat_l(i,x,s)∧(∃ u v,kpair_sat_l(x,u,v)∧oc_pair_sat_l(u,v,a)))⟫

set_predicate VpHomNodeEntry / vp_hom_node_entry_m (s i a) in M using I,Z.1 :=
  ⟪∃ x,entry_sat_l(i,x,s)∧∃ u v,kpair_sat_l(x,u,v)∧oc_pair_sat_l(u,v,a)⟫

include Z in
theorem vp_hom_letter_unique {x a b:M.Domain}(h:VpHomLetter Z x a)(k:VpHomLetter Z x b):a=b:=by
  obtain ⟨u,v,uv,ca⟩:=h
  obtain ⟨u',v',uv',cb⟩:=k
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M uv uv'
  exact oc_pair_unique_l I Z ca cb

include Z in
theorem vp_hom_letter_injective {x y a:M.Domain}(h:VpHomLetter Z x a)(k:VpHomLetter Z y a):x=y:=by
  obtain ⟨u,v,uv,ca⟩:=h
  obtain ⟨u',v',uv',cb⟩:=k
  obtain ⟨rfl,rfl⟩:=oc_pair_injective_l I Z ca cb
  exact kpair_unique_l M Z.1 uv uv'

include Z in
theorem vp_hom_node_exists {w Ω Y F s:M.Domain}(hw:M.IsOmega w)(oΩ:M.IsOrdinal Ω)
    (pair:M.IsCartesianProduct I Y w Ω)(space:Fseq_space_d I w Y F)(hs:M.mem s F):
    ∃ c,VpHomNode Z w s c:=by
  obtain ⟨n,nw,sf⟩:=(space s).mp hs
  let ρ:Env M 1:=⟨fun _=>s,fun _=>s⟩
  let φ:BinarySchema 1:={code:=closedₛ vp_hom_node_entry_m (.bound 2) (.bound 1) .newest}
  have sat i a:φ.denote ρ i a↔∃ x,Entry_d M i x s∧VpHomLetter Z x a:=by
    simp only [φ,schema_eval]
    exact vp_hom_node_entry_sat_l Z _ _ _ _
  have tot i (hi:M.mem i n):∃ a,φ.denote ρ i a:=by
    obtain ⟨x,xY,ix⟩:=sf.2.2 i hi
    obtain ⟨u,uw,v,vΩ,uv⟩:=(pair x).mp xY
    obtain ⟨a,ca⟩:=oc_pair_exists_l I Z (hw.members_areOrdinals (ZF.modelsKP Z) u uw) (oΩ.mem vΩ)
    exact ⟨a,(sat i a).mpr ⟨x,ix,u,v,uv,ca⟩⟩
  have uniq i (_:M.mem i n) a b (ha:φ.denote ρ i a)(hb:φ.denote ρ i b):a=b:=by
    obtain ⟨x,ix,xa⟩:=(sat i a).mp ha
    obtain ⟨y,iy,yb⟩:=(sat i b).mp hb
    have eq:=sf.1.2 i x y ix iy
    exact vp_hom_letter_unique Z xa (eq.symm ▸ yb)
  obtain ⟨A,read⟩:=ZF.exists_functionalImageOn Z φ ρ n tot uniq
  obtain ⟨h,hf,hr⟩:=ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := n) (target := A) tot uniq
    (fun i a hi ha => (read a).mpr ⟨i,hi,ha⟩)
  have hfO:M.IsOrdinalValuedSequence I h n:=
    ⟨⟨hw.members_areOrdinals (ZF.modelsKP Z) n nw,hf.1,hf.2.1⟩,fun i _ a ia=>by
      obtain ⟨x,ix,u,v,uv,ca⟩:=(sat i a).mp ((hr i a).mp ia).2
      exact (oc_pair_types_l I Z ca).2.2⟩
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
theorem vp_hom_node_unique {w s a b:M.Domain}(_hw:M.IsOmega w)
    (h:VpHomNode Z w s a)(k:VpHomNode Z w s b):a=b:=by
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
      exact (vp_hom_letter_unique Z sa sy).symm ▸ iy
    · intro ix
      obtain ⟨s',is,sa⟩:=ag i x ix
      obtain ⟨y,iy,sy⟩:=fa i s' is
      exact (vp_hom_letter_unique Z sa sy).symm ▸ iy
  exact oc_seq_unique_l I Z ca (eq.symm ▸ cb)

include Z in
theorem vp_hom_node_injective {w s t a:M.Domain}(hw:M.IsOmega w)
    (fs:M.IsSetFunction I s)(ft:M.IsSetFunction I t)
    (h:VpHomNode Z w s a)(k:VpHomNode Z w t a):s=t:=by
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
    exact (vp_hom_letter_injective Z xa ya).symm ▸ iy
  · intro ix
    obtain ⟨a,ia,xa⟩:=ga i x ix
    obtain ⟨y,iy,ya⟩:=af i a ia
    exact (vp_hom_letter_injective Z xa ya).symm ▸ iy

include Z ZN in
theorem vp_hom_node_image (e:FullMap M N){w s c:M.Domain}(hw:M.IsOmega w)
    (h:VpHomNode Z w s c):VpHomNode ZN (e.map w) (e.map s) (e.map c):=by
  obtain ⟨F,ca,fa,af⟩:=h
  have letter {x a:M.Domain} (l:VpHomLetter Z x a):VpHomLetter ZN (e.map x) (e.map a):=by
    obtain ⟨u,v,uv,cp⟩:=l
    exact ⟨e.map u,e.map v,image_kpair_l e.map e.full uv,oc_pair_image_l Z ZN e.map e.inj e.full cp⟩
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
#print axioms vp_hom_node_exists
#print axioms vp_hom_node_unique
#print axioms vp_hom_node_injective
#print axioms vp_hom_node_image
end UltimateL.HODSeat.RelativeDegree.Vopenka
