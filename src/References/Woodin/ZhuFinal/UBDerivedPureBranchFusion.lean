import UBDerivedPureNodeTree
import YesMetaZFC.SetTheory.CountableChoice
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "J"=>kp_pair_l K
set_option maxHeartbeats 4000000

include Z in
/-- A full old branch through one pstar node tree has a single
same-stem condition realizing all of its nodes in every generic.
The fusion uses internal DC and the actual countable completeness
of the Mathias measure. -/
theorem vp_pure_branch_fusion {w F X U P L b p0 τ t W T Y a:M.Domain}
    (hw:M.IsOmega w)(dc:Dc_d J w)(space:Fseq_space_d J w X F)
    (words:Fseq_space_d J w Y W)(af:M.IsSetFunctionFromTo J a w Y)
    (ab:Branch_d W T a)
    (ult:Maximal_d (ℳ:=M) X U)(cc:FilterZF.Cc_d w X U)
    (O:Cond_order_d M P L P)(bp:M.mem b P)(top:∀q,M.mem q P→Rd_entry_d q b L)
    (p0P:M.mem p0 P)
    (pc:∀p,M.mem p P↔MathiasCondition Z w F X U p)
    (order:∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧MathiasOrder p q)
    (law:VpPureNodeTree Z w F X U P L b p0 τ t W T):
    ∃ V pstar,MathiasTree Z w F X U t V∧KPair_d M pstar t V∧M.mem pstar P∧Rd_entry_d pstar p0 L∧
      ∀ G,(gen:Generic_d M P L P G)→G pstar→
      ∀(e:FullMap M (extension_l M Z P L P G)),(∀c,Gval_d M P L P G c (e.map c))→
      ∀T',Qval_d M P L P G τ T'→Branch_d (e.map W) T' (e.map a):=by
  obtainₛ D,pow:=⟪𝒫(F)⟫
  obtainₛ C,cr:=⟪w∪D⟫
  obtainₛ S,sr,read:=⟪n,V∈C | n∈w∧V∈D∧∃s∈W,Fn0_d(n,Y,s)∧s⊆a∧
    VpPureNodeAt(w,F,X,U,P,L,b,p0,τ,t,s,V)⟫ using J
  have all n(nw:M.mem n w):∃V,M.mem V D∧Rd_entry_d n V S:=by
    obtain ⟨s,sf,sr,_⟩:=ds_prefix_l J Z hw af nw
    have sw:=(words s).mpr ⟨n,nw,sf⟩
    have sub:=(ds_restrict_iff_l J sf af.1).mp sr
    obtain ⟨_,V,v⟩:=(law s).mp (ab s sw sub)
    have vd:=(pow V).mpr (fun s sv=>(v.1.2.2.1 s sv).1)
    exact ⟨V,vd,(read n V).mpr ⟨(cr n).mpr (.inl nw),(cr V).mpr (.inr vd),nw,vd,s,sw,fn0_of_function_l K sf,sub,v⟩⟩
  obtain ⟨g,gf,select⟩:=dc_uniformize_l Z hw dc all
  have fr:=fn0_function_l K gf
  have hit i V (iv:Rd_entry_d i V g):= ((read i V).mp (select i V iv)).2.2.2.2
  have trees i V (iv:Rd_entry_d i V g):MathiasTree Z w F X U t V:=by
    obtain ⟨s,_,_,_,h⟩:=hit i V iv
    exact h.1
  obtain ⟨V,vt,sub⟩:=prikry_countable_tree_intersection Z hw space ult cc fr trees
  obtain ⟨p,ppair⟩:=J.total t V
  have pp:=(pc p).mpr ⟨t,V,ppair,vt⟩
  have below {i V₀} (iv:Rd_entry_d i V₀ g) {q} (qp:KPair_d M q t V₀) (qq:M.mem q P):Rd_entry_d p q L:=
    (order p q).mpr ⟨pp,qq,t,V,t,V₀,ppair,qp,fun _ h=>h,sub i V₀ iv⟩
  obtain ⟨z,_,zw⟩:=hw.1.1
  obtain ⟨V₀,_,zv⟩:=fr.2.2 z zw
  obtain ⟨s,_,_,_,_,q,qq,c,qp,q0,ck,fq⟩:=hit z V₀ zv
  have p0:Rd_entry_d p p0 L:=O.2 p q p0 pp qq p0P (below zv qp qq) q0
  refine ⟨V,p,vt,ppair,pp,p0,?_⟩
  intro G gen pg e ground T' tv
  have bg:=gen.upward p b pg bp (top p pp)
  intro v vw va
  obtain ⟨u,uw,rfl⟩:=(e.full W v).mp vw
  obtain ⟨n,nw,uf⟩:=(words u).mp uw
  have ua: M.MemberSubset u a:=(image_subset_iff_l e.map e.inj e.full).mp va
  obtain ⟨V₁,vD,nv⟩:=fr.2.2 n nw
  obtain ⟨s,sw,sf,sa,st,q,qq,c,qp,q0,ck,fq⟩:=hit n V₁ nv
  have us: u=s:=((ds_restrict_iff_l J uf af.1).mpr ua).eq Z.1
    ((ds_restrict_iff_l J (fn0_function_l K sf) af.1).mpr sa)
  subst s
  have qg:=gen.upward p q pg qq (below nv qp qq)
  exact vp_checked_mem_truth Z O gen bg qg e ground ck tv fq

#print axioms vp_pure_branch_fusion
end UltimateL.HODSeat.RelativeDegree.Vopenka
