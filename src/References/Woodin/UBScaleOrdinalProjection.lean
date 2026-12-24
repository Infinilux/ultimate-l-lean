import UBScaleDisjointAbsolute
import YesMetaZFC.SetTheory.Descriptive.Tree.HistoryTree
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

def CoordinateMap (_w _A _B X Y f d : M.Domain) : Prop :=
  M.IsSetFunctionFromTo I d X Y ∧
    ∀ x y, Rd_entry_d x y d ↔ M.mem x X ∧ M.mem y Y ∧
      ∃ i a b, KPair_d M x i a ∧ KPair_d M y i b ∧ Rd_entry_d a b f

include Z in
theorem coordinate_map_exists {w A B X Y f : M.Domain}
    (prodX : M.IsCartesianProduct I X w A) (prodY : M.IsCartesianProduct I Y w B)
    (ff : M.IsSetFunctionFromTo I f A B) :
    ∃ d, CoordinateMap Z w A B X Y f d := by
  obtainₛ (point) d,df,read := ⟪x ∈ X ↦ y ∈ Y |
    ∃ i a b, kpair0_sat_l(x,i,a) ∧ kpair0_sat_l(y,i,b) ∧ rd_entry0_sat_l(a,b,f)⟫ using I
  case value =>
    intro x xX
    obtain ⟨i,iw,a,aA,xa⟩ := (prodX x).mp xX
    obtain ⟨b,bB,ab⟩ := ff.2.2 a aA
    obtain ⟨y,yb⟩ := I.total i b
    refine ⟨y,(prodY y).mpr ⟨i,iw,b,bB,yb⟩,⟨i,a,b,xa,yb,ab⟩,?_⟩
    rintro y' ⟨i',a',b',xa',yb',ab'⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M xa xa'
    obtain rfl := ff.1.2 a b b' ab ab'
    exact kpair_unique_l M Z.1 yb yb'
  refine ⟨d,df,fun x y=>?_⟩
  exact ⟨fun xy=>⟨df.input_mem_of_pairMember xy,df.output_mem_of_pairMember xy,((read x y).mp xy).2⟩,
    fun h=>(read x y).mpr ⟨h.1,h.2.2⟩⟩

include Z in
theorem coordinate_keep {w A B X Y f d : M.Domain}
    (cm : CoordinateMap Z w A B X Y f d) {u v i a : M.Domain}
    (uv : Rd_entry_d u v d) (pair : KPair_d M u i a) :
    ∃ b, KPair_d M v i b := by
  obtain ⟨_,_,i',a',b,ua,vb,ab⟩ := (cm.2 u v).mp uv
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair ua
  exact ⟨b,vb⟩

include Z in
theorem coordinate_right_inverse {w A B X Y f g d l : M.Domain}
    (cm : CoordinateMap Z w A B X Y f d) (lm : CoordinateMap Z w B A Y X g l)
    (_prodX : M.IsCartesianProduct I X w A)
    (inv : ∀ b a, Rd_entry_d b a g → Rd_entry_d a b f) :
    ∀ y x, Rd_entry_d y x l → Rd_entry_d x y d := by
  intro y x yx
  obtain ⟨yy,xx,i,b,a,yb,xa,ba⟩ := (lm.2 y x).mp yx
  exact (cm.2 x y).mpr ⟨xx,yy,i,a,b,xa,yb,inv b a ba⟩

include Z in
theorem recode_keeps_projection {w A X Y f p q x : M.Domain}
    (prodX : M.IsCartesianProduct I X w A)
    (ff : M.IsSetFunctionFromTo I f X Y)
    (fp : M.IsSetFunctionFromTo I p w X) (rec : Fseq_recode_d I f p q)
    (keep : ∀ u v, Rd_entry_d u v f → ∀ i a, KPair_d M u i a → ∃ b, KPair_d M v i b) :
    M.IsLeftFunctionProjection I x p w w ↔ M.IsLeftFunctionProjection I x q w w := by
  have fq := rec.function_l I Z ff fp
  have graph i z : (∃ u a, Rd_entry_d i u p ∧ KPair_d M u z a) ↔
      ∃ v b, Rd_entry_d i v q ∧ KPair_d M v z b := by
    constructor
    · rintro ⟨u,a,iu,ua⟩
      obtain ⟨v,_,uv⟩ := ff.2.2 u (fp.output_mem_of_pairMember iu)
      obtain ⟨b,vb⟩ := keep u v uv z a ua
      exact ⟨v,b,(rec.2 i v).mpr ⟨u,iu,uv⟩,vb⟩
    · rintro ⟨v,b,iv,vb⟩
      obtain ⟨u,iu,uv⟩ := (rec.2 i v).mp iv
      obtain ⟨z',_,a,_,ua⟩ := (prodX u).mp (fp.output_mem_of_pairMember iu)
      obtain ⟨b',vb'⟩ := keep u v uv z' a ua
      exact ⟨u,a,iu,(kpair_injective_l M vb' vb).1 ▸ ua⟩
  exact ⟨fun h=>⟨h.1,fun i z=>(h.2 i z).trans (graph i z)⟩,
    fun h=>⟨h.1,fun i z=>(h.2 i z).trans (graph i z).symm⟩⟩

include Z in
theorem projection_pull_equiv {w A X Y D L F G T S : M.Domain}
    (hw : M.IsOmega w) (prodX : M.IsCartesianProduct I X w A)
    (fs : Fseq_space_d I w X F) (gs : Fseq_space_d I w Y G)
    (fd : M.IsSetFunctionFromTo I D X Y) (fl : M.IsSetFunctionFromTo I L Y X)
    (inv : ∀ y x, Rd_entry_d y x L → Rd_entry_d x y D)
    (keep : ∀ u v, Rd_entry_d u v D → ∀ i a, KPair_d M u i a → ∃ b, KPair_d M v i b)
    (pull : Tr_pull_d I D F T S) (x : M.Domain) :
    Tp_projection_d I w w X F S x ↔ Tp_projection_d I w w Y G T x := by
  constructor
  · rintro ⟨p,fp,pb,px⟩
    obtain ⟨q,fq,pq⟩ := ZF.fseq_compose_l I Z fd fp
    exact ⟨q,fq,(pull.branch_l I Z hw fd fs gs fp pq).mp pb,
      (recode_keeps_projection Z prodX fd fp pq keep).mp px⟩
  · rintro ⟨q,fq,qb,qx⟩
    obtain ⟨p,fp,qp⟩ := ZF.fseq_compose_l I Z fl fq
    obtain ⟨q',fq',pq'⟩ := ZF.fseq_compose_l I Z fd fp
    have eq : q'=q := Z.1.eq_of_same_members _ _ (fun z=>by
      constructor
      · intro zq'
        obtain ⟨i,v,pair⟩ := fq'.1.1 z zq'
        obtain ⟨u,iu,uv⟩ := (pq'.2 i v).mp ⟨z,pair,zq'⟩
        obtain ⟨v',iv',v'u⟩ := (qp.2 i u).mp iu
        have e := fd.1.2 u v v' uv (inv v' u v'u)
        obtain ⟨z',pair',zq⟩ := e.symm ▸ iv'
        exact kpair_unique_l M Z.1 pair' pair ▸ zq
      · intro zq
        obtain ⟨i,v,pair⟩ := fq.1.1 z zq
        obtain ⟨u,_,vu⟩ := fl.2.2 v (fq.output_mem_of_pairMember ⟨z,pair,zq⟩)
        have iu := (qp.2 i u).mpr ⟨v,⟨z,pair,zq⟩,vu⟩
        obtain ⟨z',pair',zq'⟩ := (pq'.2 i v).mpr ⟨u,iu,inv v u vu⟩
        exact kpair_unique_l M Z.1 pair' pair ▸ zq')
    subst q'
    exact ⟨p,fp,(pull.branch_l I Z hw fd fs gs fp pq').mpr qb,
      (recode_keeps_projection Z prodX fd fp pq' keep).mpr qx⟩

#print axioms coordinate_map_exists
#print axioms projection_pull_equiv
end UltimateL.HODSeat.UBScaleSource
