import ColumnReadyConeComparatorSyntax
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1600000

set_predicate VpConeHit / vp_cone_hit_m (R S A B L p c d v) in M :=
  ⟪v∈B∧∃x∈R,rd_entry0_sat_l(c,x,A)∧RelDegree(R,S,x,d)∧VpConeRaw(L,p,x,v)⟫

theorem vp_cone_value_unique {R A B L o p x v t : M.Domain}
    (uniq : ∀v t,M.mem v B→M.mem t B→VpConeRaw L p x v→VpConeRaw L p x t→v=t)
    (one : VpConeValue R A B L o p x v) (two : VpConeValue R A B L o p x t) : v=t := by
  rcases one.2 with yes|no
  · rcases two.2 with yes'|no'
    · exact uniq v t one.1 two.1 yes.2 yes'.2
    · exact (no'.1 yes.1).elim
  · rcases two.2 with yes'|no'
    · exact (no.1 yes'.1).elim
    · exact no.2.trans no'.2.symm

theorem vp_raw_code_valid {R S A B L p g c : M.Domain}
    (cr : M.mem c R) (gf : M.IsSetFunction I g)
    (le : ∀x y,M.mem x R→M.mem y R→(Rd_entry_d x y A↔RelLe S x y))
    (read : ∀x,M.mem x R→Rd_entry_d c x A→∀d,RelDegree R S x d→
      ∃v,M.mem v B∧VpConeRaw L p x v∧Rd_entry_d d v g)
    (unique : ∀x v t,M.mem x R→M.mem v B→M.mem t B→VpConeRaw L p x v→VpConeRaw L p x t→v=t) :
    VpConeValid R A B L p := by
  refine ⟨c,cr,?_,?_⟩
  · intro x xr cx
    obtain ⟨d,degree⟩ := relative_degree Z R S x
    obtain ⟨v,vb,raw,_⟩ := read x xr cx d degree
    exact ⟨v,vb,raw⟩
  · intro x xr y yr cx cy xy yx v vb t tb vx ty
    obtain ⟨d,dx⟩ := relative_degree Z R S x
    obtain ⟨e,dy⟩ := relative_degree Z R S y
    obtain rfl := (relative_degree_eq Z xr yr dx dy).mpr
      ⟨(le x y xr yr).mp xy,(le y x yr xr).mp yx⟩
    obtain ⟨a,ab,xa,da⟩ := read x xr cx d dx
    obtain ⟨b,bb,yb,db⟩ := read y yr cy d dy
    have va := unique x v a xr vb ab vx xa
    have tb' := unique y t b yr tb bb ty yb
    exact va.trans ((gf.2 _ _ _ da db).trans tb'.symm)

theorem vp_cone_rep_exists {w R S A B L o p D F X : M.Domain}
    (_real : Baire_d I w R) (space : RelDegreeSpace R S D)
    (le : ∀x y,M.mem x R→M.mem y R→(Rd_entry_d x y A↔RelLe S x y))
    (secs : RelSectionSet D F B X) (pr : M.mem p R) (ob : M.mem o B)
    (zero : ∀d a,Rd_entry_d d a F→M.mem o a)
    (typed : ∀x d v a,M.mem x R→M.mem v B→RelDegree R S x d→VpConeRaw L p x v→
      Rd_entry_d d a F→M.mem v a) :
    ∃g,M.mem g X∧VpConeRep R S A B L o p g := by
  by_cases valid : VpConeValid R A B L p
  · obtain ⟨c,cr,cover,consistent⟩ := valid
    have unique d v t (hv : VpConeHit R S A B L p c d v) (ht : VpConeHit R S A B L p c d t) : v=t := by
      obtain ⟨vb,x,xr,cx,dx,vx⟩ := hv
      obtain ⟨tb,y,yr,cy,dy,ty⟩ := ht
      have eq := (relative_degree_eq Z xr yr dx dy).mp rfl
      exact consistent x xr y yr cx cy ((le x y xr yr).mpr eq.1) ((le y x yr xr).mpr eq.2) v vb t tb vx ty
    obtainₛ (point) g,gf,law := ⟪d∈D ↦ v∈B | VpConeHit(R,S,A,B,L,p,c,d,v)∨
      ((∀u∈B,¬VpConeHit(R,S,A,B,L,p,c,d,u))∧GhEqual(v,o))⟫ using I
    case value =>
      intro d dd
      by_cases hit : ∃v,M.mem v B∧VpConeHit R S A B L p c d v
      · obtain ⟨v,vb,h⟩ := hit
        exact ⟨v,vb,.inl h,fun t ht=>ht.elim (unique d v t h ·) (fun n=>(n.1 v vb h).elim)⟩
      · exact ⟨o,ob,.inr ⟨fun t tb h=>hit ⟨t,tb,h⟩,rfl⟩,
          fun t ht=>ht.elim (fun h=> (hit ⟨t,h.1,h⟩).elim) (fun h=>h.2.symm)⟩
    have sec : RelSection D F B g := ⟨fn0_of_function_l K gf,fun d a v da dv=>by
      obtain ⟨_,h⟩ := (law d v).mp dv
      rcases h with hit|no
      · obtain ⟨vb,x,xr,cx,dx,raw⟩ := hit
        exact typed x d v a xr vb dx raw da
      · exact no.2.symm ▸ zero d a da⟩
    refine ⟨g,(secs g).mpr sec,c,cr,?_⟩
    intro x xr cx d dx
    obtain ⟨v,vb,raw⟩ := cover x xr cx
    have dd := (space d).mpr ⟨x,xr,dx⟩
    exact ⟨v,vb,⟨vb,.inl ⟨⟨c,cr,cover,consistent⟩,raw⟩⟩,
      (law d v).mpr ⟨dd,.inl ⟨vb,x,xr,cx,dx,raw⟩⟩⟩
  · obtain ⟨g,gf,read⟩ := fn0_constant_l K (A:=D) ob
    have sec : RelSection D F B g := ⟨gf,fun d a v da dv=>
      (((read d v).mp dv).2).symm ▸ zero d a da⟩
    exact ⟨g,(secs g).mpr sec,p,pr,fun x xr _ d dx=>
      ⟨o,ob,⟨ob,.inr ⟨valid,rfl⟩⟩,(read d o).mpr ⟨(space d).mpr ⟨x,xr,dx⟩,rfl⟩⟩⟩

#print axioms vp_raw_code_valid
#print axioms vp_cone_rep_exists
end UltimateL.RouteCol

