import FakeSupUniformRanks
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 7000000

/-- Native enumeration of all finite words on the actual natural numbers. -/
theorem finite_prefix_enum {w R : M.Domain} (real:Baire_d J w R) :
    ∃ T E,Fseq_space_d J w w T ∧ M.IsSetFunctionFromTo J E w T ∧ M.IsSetSurjectiveOnto J E w T := by
  obtain ⟨T,ts⟩ := ZF.fseq_space_exists_l J Z real.1 w
  obtain ⟨id,ij⟩ := ZF.exists_identityBijection Z J w
  obtain ⟨e,ei⟩ := ZF.countable_fseq_l J Z real.1 ⟨id,ij.1⟩ ts
  obtain ⟨z,ze,zw⟩ := real.1.1.1
  obtain ⟨r,rf,_⟩ := ZF.exists_constantFunction Z J (source:=w) zw
  obtain ⟨s,sf,_,_⟩ := ds_prefix_l J Z real.1 rf zw
  have st := (ts s).mpr ⟨z,zw,sf⟩
  obtainₛ (point) E,ef,er := ⟪i∈w ↦ t∈T | rd_entry0_sat_l(t,i,e) ∨
    ((∀ u∈T,¬rd_entry0_sat_l(u,i,e))∧t=s)⟫ using J
  case value =>
    intro i iw
    by_cases hit : ∃ t,M.mem t T ∧ Rd_entry_d t i e
    · obtain ⟨t,tT,ti⟩ := hit
      exact ⟨t,tT,.inl ti,fun u h=>h.elim (fun ui=>ei.2 t u i ti ui) (fun no=>(no.1 t tT ti).elim)⟩
    · exact ⟨s,st,.inr ⟨fun u ut ui=>hit ⟨u,ut,ui⟩,rfl⟩,
        fun u h=>h.elim (fun ui=>(hit ⟨u,ei.1.input_mem_of_pairMember ui,ui⟩).elim) (fun eq=>eq.2.symm)⟩
  refine ⟨T,E,ts,ef,?_⟩
  intro t tT
  obtain ⟨i,iw,ti⟩ := ei.1.2.2 t tT
  exact ⟨i,iw,(er i t).mpr ⟨iw,.inl ti⟩⟩

set_predicate PrefixRankVector / prefixRankVector_m (w B F x v) in M :=
  ⟪∀ i∈w,∀ h∈B,rd_entry0_sat_l(i,h,F)→∀ a,rd_entry0_sat_l(i,a,v)↔rd_entry0_sat_l(x,a,h)⟫

theorem rank_vectors {w X γ B F : M.Domain}
    (bs:M.IsFunctionSpace J B X γ) (ff:M.IsSetFunctionFromTo J F w B) :
    ∃ C Y,M.IsFunctionSpace J Y w γ ∧ M.IsSetFunctionFromTo J C X Y ∧
      ∀ x v,Rd_entry_d x v C→PrefixRankVector w B F x v := by
  obtain ⟨Y,ys⟩ := ZF.exists_functionSpace Z J w γ
  obtainₛ (point) C,cf,cr := ⟪x∈X ↦ v∈Y | v∈Y ∧ PrefixRankVector(w,B,F,x,v)⟫ using J
  case total =>
    intro x xX
    obtainₛ (point) v,vf,vr := ⟪i∈w ↦ a∈γ | ∃ h∈B,rd_entry0_sat_l(i,h,F) ∧ rd_entry0_sat_l(x,a,h)⟫ using J
    case value =>
      intro i iw
      obtain ⟨h,hB,ih⟩ := ff.2.2 i iw
      obtain ⟨a,aγ,xa⟩ := ((bs h).mp hB).2.2 x xX
      refine ⟨a,aγ,⟨h,hB,ih,xa⟩,?_⟩
      rintro b ⟨g,gB,ig,xb⟩
      obtain rfl := ff.1.2 i h g ih ig
      exact ((bs h).mp hB).1.2 x a b xa xb
    refine ⟨v,(ys v).mpr vf,?_⟩
    intro i iw h hB ih a
    refine (vr i a).trans ⟨?_,fun xa=>⟨iw,h,hB,ih,xa⟩⟩
    rintro ⟨_,g,gB,ig,xa⟩
    exact (ff.1.2 i g h ig ih) ▸ xa
  case unique =>
    rintro x _ v u ⟨vY,vr⟩ ⟨uY,ur⟩
    have vf := (ys v).mp vY
    have uf := (ys u).mp uY
    apply vf.1.1.eq_of_pairMember_iff Z.1 uf.1.1
    intro i a
    constructor
    · intro ia
      have iw := vf.input_mem_of_pairMember ia
      obtain ⟨h,hB,ih⟩ := ff.2.2 i iw
      exact (ur i iw h hB ih a).mpr ((vr i iw h hB ih a).mp ia)
    · intro ia
      have iw := uf.input_mem_of_pairMember ia
      obtain ⟨h,hB,ih⟩ := ff.2.2 i iw
      exact (vr i iw h hB ih a).mpr ((ur i iw h hB ih a).mp ia)
  exact ⟨C,Y,ys,cf,fun x v xv=>((cr x v).mp xv).2.2⟩

theorem restriction_same_length {w R n m s y y' : M.Domain}
    (real:Baire_d J w R) (nw:M.mem n w) (mw:M.mem m w)
    (yr:M.mem y R) (y'r:M.mem y' R)
    (one:M.IsRestrictionOf J s y n) (two:M.IsRestrictionOf J s y' m) : n=m := by
  apply Z.1.eq_of_same_members
  intro i
  constructor
  · intro in'
    obtain ⟨a,_,ia⟩ := ((real.2 y).mp yr).2.2 i ((real.1.isOrdinal K).transitive n nw i in')
    exact ((two.2 i a).mp ((one.2 i a).mpr ⟨in',ia⟩)).1
  · intro im
    obtain ⟨a,_,ia⟩ := ((real.2 y').mp y'r).2.2 i ((real.1.isOrdinal K).transitive m mw i im)
    exact ((one.2 i a).mp ((two.2 i a).mpr ⟨im,ia⟩)).1

theorem restriction_same_plug {w n s y y' t r : M.Domain}
    (one:M.IsRestrictionOf J s y n) (two:M.IsRestrictionOf J s y' n) :
    GhPlug Z w n y t r ↔ GhPlug Z w n y' t r := by
  have fwd (p:GhPlug Z w n y t r) : GhPlug Z w n y' t r :=
    ⟨fun i in' a ia=>p.1 i in' a ((one.2 i a).mp ((two.2 i a).mpr ⟨in',ia⟩)).2,p.2⟩
  have back (p:GhPlug Z w n y' t r) : GhPlug Z w n y t r :=
    ⟨fun i in' a ia=>p.1 i in' a ((two.2 i a).mp ((one.2 i a).mpr ⟨in',ia⟩)).2,p.2⟩
  exact ⟨fwd,back⟩

/-- A row rank chosen for any extension of a finite word may be used
for every other extension of precisely that word. -/
theorem prefix_table_transport {w R Y Λ G X s γ h y n : M.Domain}
    (real:Baire_d J w R) (yr:M.mem y R) (nw:M.mem n w)
    (res:M.IsRestrictionOf J s y n)
    (table:PrefixRankTable Z w R Y Λ G X s γ h) :
    ∀ x x' a,Rd_entry_d x a h→Rd_entry_d x' a h→∃ f,RestrictedTransport Z w R Y Λ y G n x x' f := by
  intro x x' a xa x'a
  obtain ⟨m,mw,y',y'r,res',hf,law⟩ := table
  obtain rfl := restriction_same_length Z real nw mw yr y'r res res'
  obtain ⟨f,nd,act⟩ := law x (hf.input_mem_of_pairMember xa) x' (hf.input_mem_of_pairMember x'a)
    a (hf.output_mem_of_pairMember xa) xa x'a
  exact ⟨f,nd,fun t tr u ur tu r rr s sr pr ps v vY v' v'Y cv' cv=>
    act t tr u ur tu r rr s sr ((restriction_same_plug Z res res').mp pr)
      ((restriction_same_plug Z res res').mp ps) v vY v' v'Y cv' cv⟩

#print axioms finite_prefix_enum
#print axioms rank_vectors
#print axioms prefix_table_transport
end UltimateL.RouteUniform
