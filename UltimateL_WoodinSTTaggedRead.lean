import UltimateL_WoodinSTTaggedSum

/-! The disjoint sum reads each address through its own summand.
In particular it reads *the same* real graph from image filters. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ D H C A f P L B τ E₀ E σ X G Y F Q W J₀ t a b d e j U : M.Domain}

variable (cat : GhSTCatalogue Z w R θ D C E) (sum : GhSTSum Z w D C Q W J₀ t)
    (part : GhSTComponent (M:=M) C A f P L B τ E₀)

include cat sum part

theorem gh_st_part_condition (ad : Rd_entry_d a d f) :
    M.mem d Q ↔ M.mem a P := by
  refine ⟨?_,fun ap => (sum.condition d).mpr ⟨A,f,P,L,B,τ,E₀,part,a,ap,ad⟩⟩
  intro dq
  obtain ⟨_,_,_,_,_,_,_,other,b,bp,bd⟩ := (sum.condition d).mp dq
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := cat.apart part other ad bd
  exact (cat.emb part).2 b a d bd ad ▸ bp

theorem gh_st_part_up (ad : Rd_entry_d a d f) (de : Rd_entry_d d e W) :
    ∃ b, M.mem b P ∧ Rd_entry_d b e f ∧ Rd_entry_d a b L := by
  obtain ⟨_,_,_,_,_,_,_,other,c,_,b,bp,cd,be,cb⟩ := (sum.order d e).mp de
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := cat.apart part other ad cd
  obtain rfl := (cat.emb part).2 a c d ad cd
  exact ⟨b,bp,be,cb⟩

theorem gh_st_part_down (ad : Rd_entry_d a d f) (ed : Rd_entry_d e d W) :
    ∃ b, M.mem b P ∧ Rd_entry_d b e f ∧ Rd_entry_d b a L := by
  obtain ⟨_,_,_,_,_,_,_,other,b,bp,c,_,be,cd,bc⟩ := (sum.order e d).mp ed
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := cat.apart part other ad cd
  obtain rfl := (cat.emb part).2 a c d ad cd
  exact ⟨b,bp,be,bc⟩

theorem gh_st_part_test (ad : Rd_entry_d a d f) (ap : M.mem a P)
    (ju : Rd_entry_d j U J₀) :
    M.mem d U ↔ ∀ b V, Rd_entry_d b j f → Rd_entry_d b V B → M.mem a V := by
  refine ⟨fun du b V bj bv => ((sum.test ju d).mp du).2 A f P L B τ E₀ part b a V bj ad bv,
    fun all => (sum.test ju d).mpr ⟨(gh_st_part_condition Z cat sum part ad).mpr ap,?_⟩⟩
  intro A' f' P' L' B' τ' E' other b c V bj cd bv
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := cat.apart part other ad cd
  obtain rfl := (cat.emb part).2 a c d ad cd
  exact all b V bj bv

theorem gh_st_part_digit (ad : Rd_entry_d a d f) (ap : M.mem a P)
    {i x : M.Domain} (iw : M.mem i w) :
    GhLarsonNamePair t d i x ↔ GhLarsonNamePair τ a i x := by
  constructor
  · intro dig
    obtain ⟨_,_,_,_,_,_,_,_,_,other,b,_,bd,name⟩ := (sum.digit d i x).mp dig
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := cat.apart part other ad bd
    obtain rfl := (cat.emb part).2 a b d ad bd
    exact name
  · intro name
    obtain ⟨_,_,_,_,_,code⟩ := cat.localCode part
    exact (sum.digit d i x).mpr ⟨iw,code.digitBound a i x name,
      A,f,P,L,B,τ,E₀,part,a,ap,ad,name⟩

set_predicate GhSTTracks / ghSTTracks_m (f F G) in M :=
  ⟪∀ d, d ∈ G ↔ ∃ a ∈ F, rd_entry0_sat_l(a,d,f)⟫

theorem gh_st_part_value (fp : M.MemberSubset F P)
    (tracks : GhSTTracks (M:=M) f F G) (x : M.Domain) :
    GhLarsonValueOn w τ F x ↔ GhLarsonValueOn w t G x := by
  have trans i v : (M.mem i w ∧ ∃ a, M.mem a F ∧ GhLarsonNamePair τ a i v) ↔
      (M.mem i w ∧ ∃ d, M.mem d G ∧ GhLarsonNamePair t d i v) := by
    constructor
    · rintro ⟨iw,a,af,dig⟩
      have ap := fp a af
      obtain ⟨_,_,_,_,_,code⟩ := cat.localCode part
      obtain ⟨d,_,ad⟩ := (cat.emb part).1.2.2 a ((code.legal a).mpr (.inl ap))
      exact ⟨iw,d,(tracks d).mpr ⟨a,af,ad⟩,(gh_st_part_digit Z cat sum part ad ap iw).mpr dig⟩
    rintro ⟨iw,d,dg,dig⟩
    obtain ⟨a,af,ad⟩ := (tracks d).mp dg
    exact ⟨iw,a,af,(gh_st_part_digit Z cat sum part ad (fp a af) iw).mp dig⟩
  exact ⟨fun h i v => (h i v).trans (trans i v),fun h i v => (h i v).trans (trans i v).symm⟩

theorem gh_st_part_confined (filter : GhLarsonFilterOn Q W J₀ X G)
    (ad : Rd_entry_d a d f) (dg : M.mem d G) :
    ∀ e, M.mem e G → ∃ b, M.mem b P ∧ Rd_entry_d b e f := by
  intro e eg
  obtain ⟨r,_,rd,re⟩ := filter.2.2.2.2.1 d dg e eg
  obtain ⟨_,_,qr,_⟩ := gh_st_part_down Z cat sum part ad rd
  obtain ⟨b,bp,be,_⟩ := gh_st_part_up Z cat sum part qr re
  exact ⟨b,bp,be⟩

#print axioms gh_st_part_test
#print axioms gh_st_part_value
#print axioms gh_st_part_confined
end UltimateL.Intro.RankMarker
