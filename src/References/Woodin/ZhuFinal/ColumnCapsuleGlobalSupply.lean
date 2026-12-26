import ColumnCapsuleDownLocal
import UBFixedHCActualExtension
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "K'" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K'

/-- In an arbitrary true ZFC submodel with all ordinals, every
countable transitive marker T carrying the fixed x and omega extends
to an actual local Ready/root capsule. The outer supply uses the
same original N=L(A,R) and OD x. No new global seed is claimed. -/
theorem vp_fixed_hc_capsule_from_global (CW : N.Models ZFC)
    {w x T : N.Domain} (hw : N.IsOmega w) (dc : Dc_d I w)
    (allOrd : ∀a,M.IsOrdinal a→∃b,N.IsOrdinal b∧e.map b=a)
    (tt : N.TransitiveSet T) (tc : N.CardinalLessOrEqual I T w)
    (wt : N.mem w T) (xt : N.mem x T)
    {R θ A S : M.Domain}
    (real : Baire_d J (e.map w) R) (dco : Dc_d J (e.map w)) (th : Theta J R θ)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (all : ∀y,La_d S y) (xr : M.mem (e.map x) R) (od : Od_d (e.map x)) :
    ∃C,N.TransitiveSet C∧HCActual (M:=N) w C∧N.MemberSubset T C∧N.mem w C∧N.mem x C∧
      VpCapsuleFrameAt w C∧GhNativeRootDecoder (M:=N) C x decode := by
  have t' := image_transitive_l e.map e.full tt
  obtain ⟨q,qi⟩ := tc
  have count : M.CardinalLessOrEqual J (e.map T) (e.map w) :=
    ⟨e.map q,image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K') e.map e.inj e.full qi⟩
  obtain ⟨U,ur⟩ := KP.exists_insert K' (e.map T) (e.map T)
  have ut : M.TransitiveSet U := by
    intro a au b ba
    exact (ur b).mpr (.inl (((ur a).mp au).elim (fun at'=>t' a at' b ba) (fun eq=>eq ▸ ba)))
  obtain ⟨j,jf⟩ := ZF.countable_insert_l J Z real.1 count ur
  have hc : HCActual (M:=M) (e.map w) (e.map T) :=
    ⟨U,j,ut,(ur (e.map T)).mpr (.inr rfl),fn0_of_function_l K' jf.1,
      fun a _ b _ i _ ai bi=>jf.2 a b i ai bi⟩
  obtain ⟨H,hr⟩ := KP.exists_singleton K' (e.map x)
  have hR : M.MemberSubset H R := fun a ah=>((hr a).mp ah).symm ▸ xr
  obtain ⟨o,oe,ow⟩ := real.1.1.1
  have hcH : M.CardinalLessOrEqual J H (e.map w) := by
    obtain ⟨f,ff,fr⟩ := ZF.exists_constantFunction Z J (source:=H) ow
    exact ⟨f,⟨ff,fun a b c ac bc=>((hr a).mp (ff.input_mem_of_pairMember ac)).trans
      ((hr b).mp (ff.input_mem_of_pairMember bc)).symm⟩⟩
  obtain ⟨B,R',S',X,F,A',bt,bc,_,tb,sd,sub,wb,rr,hR',_,rB,_,ready,root,_,_⟩ :=
    vp_fixed_hc_literal_extension Z real dco th ar seed all xr od hR hcH ((hr (e.map x)).mpr rfl) t' hc
  obtain ⟨sB,readyB⟩ := ready
  obtain ⟨p,cert⟩ := vp_finite_seed_from_local_reals Z real.1 (fun r rr'=>((rr r).mp rr').2)
    ⟨e.map x,hR' _ ((hr _).mpr rfl)⟩ sub sd
  have pb := bt S' sB p cert.1
  have ab := bt p pb A' cert.2.2.1
  have frame : VpCapsuleFrameAt (e.map w) B := ⟨R',A',S',p,rB,ab,pb,cert,⟨sB,readyB⟩,rr⟩
  exact vp_fixed_hc_capsule_down W Z e CW hw dc allOrd tt ⟨q,qi⟩ wt xt bt
    (vp_hc_actual_countable Z bc) tb frame root

#print axioms vp_fixed_hc_capsule_from_global
end UltimateL.RouteCol

