import ColumnZhuPositiveBodies
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

set_predicate ZhuDegreeMin / zhuDegreeMin_m (b p f o d i) in M using J,K,Z.1 :=
  ⟪(∃x ∈ p,rd_entry0_sat_l(x,d,b)∧rd_entry0_sat_l(x,i,f)∧
      ∀j ∈ i,∀y ∈ p,rd_entry0_sat_l(y,d,b)→¬rd_entry0_sat_l(y,j,f))∨
    (i=o∧∀x ∈ p,¬rd_entry0_sat_l(x,d,b))⟫

include Z in
theorem zhu_minimum_refinement {R D b C p f γ o:M.Domain}
    (B:ZhuDegreeData Z R D b C) (sub:M.MemberSubset p R)
    (pos:ZhuPositive (M:=M) b D C p) (ord:M.IsOrdinal γ) (og:M.mem o γ)
    (ff:M.IsSetFunctionFromTo J f R γ):
    ∃q h,M.MemberSubset q p∧ZhuPositive (M:=M) b D C q∧
      M.IsSetFunctionFromTo J h R γ∧ZhuInvariant (M:=M) b h∧GroundEqOn f h q:=by
  have unique d i j (ig:M.mem i γ) (jg:M.mem j γ)
      (a:ZhuDegreeMin (M:=M) b p f o d i) (c:ZhuDegreeMin (M:=M) b p f o d j):i=j:=by
    rcases a with ⟨x,xp,xd,xi,no⟩|⟨ie,no⟩
    · rcases c with ⟨y,yp,yd,yj,ny⟩|⟨_,ny⟩
      · rcases KP.ordinal_trichotomy_l K (ord.mem ig) (ord.mem jg) with eq|lt|gt
        · exact eq
        · exact (ny i lt x xp xd xi).elim
        · exact (no j gt y yp yd yj).elim
      · exact (ny x xp xd).elim
    · rcases c with ⟨y,yp,yd,_,_⟩|⟨je,_⟩
      · exact (no y yp yd).elim
      · exact (Z.1.eq_of_same_members _ _ ie).trans (Z.1.eq_of_same_members _ _ je).symm
  have val d (_dd:M.mem d D):∃i,M.mem i γ∧ZhuDegreeMin (M:=M) b p f o d i:=by
    by_cases ex:∃x,M.mem x p∧Rd_entry_d x d b
    · obtain ⟨x,xp,xd⟩:=ex
      obtain ⟨a,ag,xa⟩:=ff.2.2 x (sub x xp)
      obtainₛ V,vr := ⟪i ∈ γ | ∃y ∈ p,rd_entry0_sat_l(y,d,b)∧rd_entry0_sat_l(y,i,f)⟫
      obtain ⟨i,iV,least⟩:=KP.mem_minimal_exists_d K ⟨a,(vr a).mpr ⟨ag,x,xp,xd,xa⟩⟩
      obtain ⟨ig,y,yp,yd,yi⟩:=(vr i).mp iV
      exact ⟨i,ig,.inl ⟨y,yp,yd,yi,fun j ji z zp zd zj=>least j
        ((vr j).mpr ⟨ord.transitive i ig j ji,z,zp,zd,zj⟩) ji⟩⟩
    · exact ⟨o,og,.inr ⟨fun _=>Iff.rfl,fun x xp xd=>ex ⟨x,xp,xd⟩⟩⟩
  have bound d i (a:ZhuDegreeMin (M:=M) b p f o d i):M.mem i γ:=by
    rcases a with ⟨x,xp,xd,xi,_⟩|⟨eq,_⟩
    · exact ff.output_mem_of_pairMember xi
    · exact (Z.1.eq_of_same_members _ _ eq).symm ▸ og
  obtainₛ (point) m,mf,mr := ⟪d ∈ D ↦ i ∈ γ | ZhuDegreeMin(b,p,f,o,d,i)⟫ using J
  case unique =>
    intro d dd i j a c
    exact unique d i j (bound d i a) (bound d j c) a c
  obtain ⟨h,hf,inv,fac⟩:=zhu_factor_lift Z B.map mf
  obtainₛ q,qr := ⟪x ∈ p | ∃a,rd_entry0_sat_l(x,a,f)∧rd_entry0_sat_l(x,a,h)⟫
  refine ⟨q,h,fun x xq=>((qr x).mp xq).1,?_,hf,inv,fun x xq=>((qr x).mp xq).2⟩
  intro d dd
  obtain ⟨x,xp,e,ed,xe,de⟩:=pos d dd
  obtain ⟨i,ig,ei⟩:=mf.2.2 e ed
  rcases ((mr e i).mp ei).2 with ⟨y,yp,ye,yi,no⟩|⟨_,bad⟩
  · exact ⟨y,(qr y).mpr ⟨yp,i,yi,(fac y e i ye).mpr ei⟩,e,ed,ye,de⟩
  · exact (bad x xp xe).elim

include Z in
theorem zhu_generic_invariant_cover {E:Structure.{0}} {e:FullMap M E} {R D b C P L F I γ:M.Domain} {H:E.Domain}
    (B:ZhuDegreeData Z R D b C)
    (pc:∀p,M.mem p P↔M.MemberSubset p R∧ZhuPositive (M:=M) b D C p)
    (order:∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧M.MemberSubset p q)
    (gen:Generic_d M P L P (fun p=>E.mem (e.map p) H))
    (space:M.IsFunctionSpace J F R γ)
    (inv:∀f,M.mem f I↔M.mem f F∧ZhuInvariant (M:=M) b f)
    (ord:M.IsOrdinal γ) (ne:∃o,M.mem o γ):
    ∀f,M.mem f F→∃h,M.mem h I∧ZhuGenericEq e H f h:=by
  intro f fF
  obtainₛ Q,qr := ⟪p ∈ P | ∃h ∈ I,∀x ∈ p,∃a,rd_entry0_sat_l(x,a,f)∧rd_entry0_sat_l(x,a,h)⟫
  obtain ⟨t,tg⟩:=gen.inhabited
  obtain ⟨o,og⟩:=ne
  have dense:Dense_d M P L P (fun p=>M.mem p Q) t:=by
    intro p pt
    obtain ⟨sub,pos⟩:=(pc p).mp pt.1
    obtain ⟨q,h,qp,qpos,hf,hi,eq⟩:=zhu_minimum_refinement Z B sub pos ord og ((space f).mp fF)
    have qP: M.mem q P:=(pc q).mpr ⟨fun x xq=>sub x (qp x xq),qpos⟩
    have hI: M.mem h I:=(inv h).mpr ⟨(space h).mpr hf,hi⟩
    exact ⟨q,⟨qP,fun e=>KP.mem_irrefl_d K P (e ▸ qP),(order q p).mpr ⟨qP,pt.1,qp⟩⟩,
      (qr q).mpr ⟨qP,h,hI,eq⟩⟩
  obtain ⟨p,pg,pQ⟩:=gen.meets t tg Q dense
  obtain ⟨_,h,hI,eq⟩:=(qr p).mp pQ
  exact ⟨h,hI,p,pg,eq⟩

#print axioms zhu_minimum_refinement
#print axioms zhu_generic_invariant_cover
end UltimateL.RouteCol
