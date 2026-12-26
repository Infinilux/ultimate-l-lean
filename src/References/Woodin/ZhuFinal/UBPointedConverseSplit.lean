import UBPositiveGenericReal
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2000000

/-- The actual perfect-tree condition entails literal incompatible
finite extensions. This is also the finite absoluteness form. -/
theorem vp_perfect_finite_split {w R F T : M.Domain}
    (real : Baire_d J w R) (space : Fseq_space_d J w w F)
    (perfect : VpPerfectTree (M:=M) R F T) :
    ∀ a,M.mem a T → ∃ b c,M.mem b T ∧ M.mem c T ∧
      M.MemberSubset a b ∧ M.MemberSubset a c ∧ Inc_d J b c := by
  intro a at'
  obtain ⟨x,xr,y,yr,xb,yb,ax,ay,ne⟩ := perfect.2.2 a at'
  have xf := (real.2 x).mp xr
  have yf := (real.2 y).mp yr
  obtain ⟨i,u,v,iw,iu,iv,uv⟩ := ds_differ_l J Z.1 xf yf (fun eq=>ne (eq ▸ fun _=>Iff.rfl))
  obtain ⟨m,mw,af⟩ := (space a).mp (perfect.1.1 a at')
  obtain ⟨k,sk,kw⟩ := real.1.1.2 i iw
  have bounds : ∃ n,M.mem n w ∧ M.mem i n ∧ M.MemberSubset m n := by
    rcases KP.ordinal_trichotomy_l K ((real.1.isOrdinal K).mem mw) ((real.1.isOrdinal K).mem kw) with eq|lt|gt
    · exact ⟨k,kw,sk.predecessor_mem,eq ▸ fun _ h=>h⟩
    · exact ⟨k,kw,sk.predecessor_mem,fun j jm=>(real.1.members_areOrdinals K k kw).transitive m lt j jm⟩
    · exact ⟨m,mw,(real.1.members_areOrdinals K m mw).transitive k gt i sk.predecessor_mem,fun _ h=>h⟩
  obtain ⟨n,nw,in',mn⟩ := bounds
  obtain ⟨b,bf,bc,_⟩ := ds_prefix_l J Z real.1 xf nw
  obtain ⟨c,cf,cc,_⟩ := ds_prefix_l J Z real.1 yf nw
  have ab := ds_prefix_mono_l J af bf.1 ((ds_restrict_iff_l J af xf.1).mpr ax) bc mn
  have ac := ds_prefix_mono_l J af cf.1 ((ds_restrict_iff_l J af yf.1).mpr ay) cc mn
  exact ⟨b,c,xb b ((space b).mpr ⟨n,nw,bf⟩) ((ds_restrict_iff_l J bf xf.1).mp bc),
    yb c ((space c).mpr ⟨n,nw,cf⟩) ((ds_restrict_iff_l J cf yf.1).mp cc),
    ab,ac,i,u,v,(bc.2 i u).mpr ⟨in',iu⟩,(cc.2 i v).mpr ⟨in',iv⟩,uv⟩

variable {N : Structure.{0}} (W : N.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "K0" => ZF.modelsKP W

theorem vp_finite_split_down (e : FullMap N M) {w R F T : N.Domain} {R' : M.Domain}
    (hw : N.IsOmega w) (real : Baire_d J (e.map w) R')
    (space : Fseq_space_d I w w F)
    (perfect : VpPerfectTree (M:=M) R' (e.map F) (e.map T)) :
    ∀ a,N.mem a T → ∃ b c,N.mem b T ∧ N.mem c T ∧
      N.MemberSubset a b ∧ N.MemberSubset a c ∧ Inc_d I b c := by
  -- Keep the existing public parameter for compatibility.
  have _ := R
  intro a at'
  obtain ⟨b,c,bt,ct,ab,ac,inc⟩ := vp_perfect_finite_split Z real
    (finite_natural_space_image Z W e hw space) perfect (e.map a) (e.mem.mpr at')
  obtain ⟨b0,bt0,eb⟩ := (e.full T b).mp bt
  obtain ⟨c0,ct0,ec⟩ := (e.full T c).mp ct
  subst b
  subst c
  have bf := (space b0).mp (e.mem.mp (perfect.1.1 _ (e.mem.mpr bt0)))
  have cf := (space c0).mp (e.mem.mp (perfect.1.1 _ (e.mem.mpr ct0)))
  obtain ⟨_,_,bf⟩ := bf
  obtain ⟨_,_,cf⟩ := cf
  obtain ⟨i,u,v,iu,iv,ne⟩ := inc
  obtain ⟨i0,u0,iu0,rfl,rfl⟩ := (image_entries_l e.map e.full bf.1.1 _ _).mp iu
  obtain ⟨i1,v0,iv0,ei,ev⟩ := (image_entries_l e.map e.full cf.1.1 _ _).mp iv
  have eq := e.inj ei
  subst i1
  exact ⟨b0,c0,bt0,ct0,(image_subset_iff_l e.map e.inj e.full).mp ab,
    (image_subset_iff_l e.map e.inj e.full).mp ac,i0,u0,v0,iu0,iv0,fun h=>ne (ev ▸ congrArg e.map h)⟩

/-- Duplicate each node in a paired tree, so that the already checked
native split-map and fusion machinery is available without any new
choice of branches. -/
theorem vp_duplicate_tree {w F T P : M.Domain}
    (space : Fseq_space_d J w w F) (np : Npair_d J w P)
    (sub : M.MemberSubset T F) (ne : ∃ a,M.mem a T)
    (split : ∀ a,M.mem a T → ∃ b c,M.mem b T ∧ M.mem c T ∧
      M.MemberSubset a b ∧ M.MemberSubset a c ∧ Inc_d J b c) :
    ∃ U,(∀ a,M.mem a U ↔ M.mem a F ∧ ∃ s,M.mem s T ∧ Fp_d J w P a s s) ∧
      (∃ a,M.mem a U) ∧ (∀ a,M.mem a U → Sp_d J w P U a) := by
  obtainₛ U,ur := ⟪a ∈ F | ∃ s ∈ T,fp_sat_l(w,P,a,s,s)⟫ using J
  have mk {s : M.Domain} (st : M.mem s T) : ∃ a,M.mem a U ∧ Fp_d J w P a s s := by
    obtain ⟨n,nw,sf⟩ := (space s).mp (sub s st)
    obtain ⟨a,af,rp⟩ := rp_exists_l J Z np sf sf
    have fp : Fp_d J w P a s s := ⟨n,nw,sf,sf,rp⟩
    exact ⟨a,(ur a).mpr ⟨(space a).mpr ⟨n,nw,af⟩,s,st,fp⟩,fp⟩
  obtain ⟨s,st⟩ := ne
  obtain ⟨a,au,_⟩ := mk st
  refine ⟨U,ur,⟨a,au⟩,?_⟩
  intro a au
  obtain ⟨_,s,st,fp⟩ := (ur a).mp au
  obtain ⟨b,c,bt,ct,sb,sc,inc⟩ := split s st
  obtain ⟨b',b'U,bfp⟩ := mk bt
  obtain ⟨c',c'U,cfp⟩ := mk ct
  exact ⟨au,b',c',b'U,c'U,(fp_sub_l J np fp bfp).mpr ⟨sb,sb⟩,
    (fp_sub_l J np fp cfp).mpr ⟨sc,sc⟩,b,b,c,c,bfp,cfp,inc⟩

#print axioms vp_perfect_finite_split
#print axioms vp_finite_split_down
#print axioms vp_duplicate_tree
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
