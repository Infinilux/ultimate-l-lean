import UltimateL_WoodinIssue30ChartChoice
/-!
# Issue 30: rank obstruction in arbitrary full-member extensions

Membership-full maps need not be elementary or surjective. An old
well-founded relation still admits a decreasing ordinal rank in the
new structure, including on new internal subsets of the old carrier.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


include Z in
theorem issue30_wf_image {N : Structure.{0}} (ZN : N.Models ZF) (k : FullMap M N)
    {X R : M.Domain} (wf : Wf_rel_d X R) :
    Wf_rel_d (k.map X) (k.map R) := by
  obtain ⟨α,F,_,fn,_,rank⟩ := wr_exists_l I Z wf
  have edge (a b f : M.Domain) := image_entry_iff_l k.map k.inj k.full
    (KP.exists_pair (ZF.modelsKP Z)) ZN.1 a b f
  intro Y sub ne
  let β := k.map α
  let G := k.map F
  obtainₛ T, read := ⟪t ∈ β | ∃ a ∈ Y, entry_sat_l(a,t,G)⟫
  obtain ⟨x,xy⟩ := ne
  obtain ⟨a,ax,rfl⟩ := (k.full X x).mp (sub x xy)
  obtain ⟨v,va,av⟩ := fn.2.2 a ax
  have hit := (read (k.map v)).mpr ⟨k.mem.mpr va,k.map a,xy,(edge a v F).mp av⟩
  obtain ⟨u,ut,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP ZN) ⟨k.map v,hit⟩
  obtain ⟨_,b,by',bu⟩ := (read u).mp ut
  obtain ⟨c,cx,rfl⟩ := (k.full X b).mp (sub b by')
  obtain ⟨r,ra,cr⟩ := fn.2.2 c cx
  have fn' := image_function_l (hEN:=ZN.1) (hPN:=KP.exists_pair (ZF.modelsKP ZN))
    k.map k.inj k.full fn
  obtain rfl := fn'.1.2 _ _ _ bu ((edge c r F).mp cr)
  refine ⟨k.map c,by',?_⟩
  intro d dy dc
  obtain ⟨e,ex,rfl⟩ := (k.full X d).mp (sub d dy)
  obtain ⟨s,sa,es⟩ := fn.2.2 e ex
  have st := (read (k.map s)).mpr ⟨k.mem.mpr sa,k.map e,dy,(edge e s F).mp es⟩
  apply least (k.map s) st
  apply k.mem.mpr
  exact ((rank.2.2 c r cr).2 s).mpr ⟨e,s,ex,(edge e c R).mpr dc,es,.inl rfl⟩


set_predicate Issue30Pack / issue30Pack_m (x a b c d e) in M :=
  ⟪∃ z y t, kpair_sat_l(x,a,z) ∧ kpair_sat_l(z,b,y) ∧
    kpair_sat_l(y,c,t) ∧ kpair_sat_l(t,d,e)⟫

include Z in
theorem issue30_pack (a b c d e : M.Domain) :
    ∃ x, Issue30Pack (M:=M) x a b c d e := by
  obtain ⟨t,tde⟩ := (kp_pair_l (ZF.modelsKP Z)).total d e
  obtain ⟨y,yct⟩ := (kp_pair_l (ZF.modelsKP Z)).total c t
  obtain ⟨z,zby⟩ := (kp_pair_l (ZF.modelsKP Z)).total b y
  obtain ⟨x,xaz⟩ := (kp_pair_l (ZF.modelsKP Z)).total a z
  exact ⟨x,z,y,t,xaz,zby,yct,tde⟩

theorem issue30_pack_inj {x a b c d e a' b' c' d' e' : M.Domain}
    (l : Issue30Pack (M:=M) x a b c d e) (r : Issue30Pack (M:=M) x a' b' c' d' e') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' := by
  obtain ⟨z,y,t,xz,zy,yt,p⟩ := l
  obtain ⟨z',y',t',xz',zy',yt',p'⟩ := r
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M xz xz'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M zy zy'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M yt yt'
  exact ⟨rfl,rfl,rfl,kpair_injective_l M p p'⟩

include Z in
theorem issue30_pack_pull {N : Structure.{0}} (ZN : N.Models ZF) (k : FullMap M N)
    {x : M.Domain} {a b c d e : N.Domain}
    (packet : Issue30Pack (M:=N) (k.map x) a b c d e) :
    ∃ i j l m n, Issue30Pack (M:=M) x i j l m n ∧
      k.map i = a ∧ k.map j = b ∧ k.map l = c ∧ k.map m = d ∧ k.map n = e := by
  obtain ⟨z,y,t,xz,zy,yt,p⟩ := packet
  have pull := @image_kpair_pull_l M N (ZF.modelsKP Z) ZN.1 k.map k.inj k.full
  obtain ⟨i,u,hu,rfl,rfl⟩ := pull xz
  obtain ⟨j,v,hv,rfl,rfl⟩ := pull zy
  obtain ⟨l,r,hr,rfl,rfl⟩ := pull yt
  obtain ⟨m,n,hp,rfl,rfl⟩ := pull p
  exact ⟨i,j,l,m,n,⟨u,v,r,hu,hv,hr,hp⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem issue30_pack_image {N : Structure.{0}} (k : FullMap M N)
    {x a b c d e : M.Domain} (packet : Issue30Pack (M:=M) x a b c d e) :
    Issue30Pack (M:=N) (k.map x) (k.map a) (k.map b) (k.map c) (k.map d) (k.map e) := by
  obtain ⟨z,y,t,xz,zy,yt,p⟩ := packet
  exact ⟨k.map z,k.map y,k.map t,image_kpair_l k.map k.full xz,
    image_kpair_l k.map k.full zy,image_kpair_l k.map k.full yt,
    image_kpair_l k.map k.full p⟩

set_predicate Issue30Pool / issue30Pool_m (w S L X) in M :=
  ⟪∀ x, x ∈ X ↔ ∃ n ∈ w, ∃ t ∈ S, ∃ s ∈ S, ∃ u ∈ L, ∃ v ∈ L, Issue30Pack(x,n,t,s,u,v)⟫

include Z in
theorem issue30_pool (w S L : M.Domain) :
    ∃ X, Issue30Pool (M:=M) w S L X := by
  obtain ⟨A,pa⟩ := ZF.exists_cartesianProduct Z I L L
  obtain ⟨B,pb⟩ := ZF.exists_cartesianProduct Z I S A
  obtain ⟨C,pc⟩ := ZF.exists_cartesianProduct Z I S B
  obtain ⟨X,px⟩ := ZF.exists_cartesianProduct Z I w C
  refine ⟨X,fun x => (px x).trans ?_⟩
  constructor
  · rintro ⟨n,nw,c,hc,xc⟩
    obtain ⟨t,ts,b,hb,cb⟩ := (pc c).mp hc
    obtain ⟨s,ss,a,ha,ba⟩ := (pb b).mp hb
    obtain ⟨u,ul,v,vl,uv⟩ := (pa a).mp ha
    exact ⟨n,nw,t,ts,s,ss,u,ul,v,vl,c,b,a,xc,cb,ba,uv⟩
  · rintro ⟨n,nw,t,ts,s,ss,u,ul,v,vl,c,b,a,xc,cb,ba,uv⟩
    exact ⟨n,nw,c,(pc c).mpr ⟨t,ts,b,(pb b).mpr ⟨s,ss,a,(pa a).mpr ⟨u,ul,v,vl,uv⟩,ba⟩,cb⟩,xc⟩

#print axioms issue30_wf_image
#print axioms issue30_pack_pull
#print axioms issue30_pool
end UltimateL.Intro.WeakCollapse
