import UltimateL_WoodinLevel

/-! Last steps of a level-based capture argument. The code, the
parameter, and the local definition are in the ambient model. The
ordinal definability needed at the end is in the smaller L(B,R). -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem level_capture {w R Γ x B T β Y : M.Domain}
    (real : Baire_d I w R) (hx : M.mem x R) (good : M.mem B Γ)
    (t : Seed (M := M) B R T) (level : Ja_d (M := M) T β Y)
    (defn : DefinedOn (M := M) Y x)
    (od : Od_d (M := relativeModel Z T) ⟨Y,la_layer_l T (ZF.models_kpi_l Z) level⟩) :
    RealCapture Z R Γ x := by
  let L := relativeModel Z T
  let W := la_model_zf_l T Z t.transitive
  have j := la_inner_l Z t.transitive
  let e : FullMap L M := ⟨Subtype.val,j.inj,j.full⟩
  let a : L.Domain := ⟨Y,la_layer_l T (ZF.models_kpi_l Z) level⟩
  let b : L.Domain := ⟨x,⟨β,Y,level,defn.1⟩⟩
  have law : DefinedOn (M := L) a b := definedOn_pull Z W e defn
  exact (capture_iff_od Z real hx).mpr ⟨B,T,good,t,b,rfl,od_of_level W od law⟩

variable (d : RankCut Z)
local_alias "K" => d.model Z
variable (k : K.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP k)
local_alias "tr" => v_transitive_l I d.rank

include k in
theorem seed_at_cut {B T : M.Domain} {r : K.Domain} (sub : M.MemberSubset B r.val)
    (s : Seed (M := M) B r.val T) :
    ∃ b t : K.Domain, b.val = B ∧ t.val = T ∧ Seed (M := K) b r t := by
  let b : K.Domain := ⟨B,v_subset_mem_l I d.rank r.property sub⟩
  obtain ⟨t,h⟩ := seed_exists k b r
  have up : Seed (M := M) B r.val t.val := by
    obtain ⟨p,hp,tc⟩ := h
    have full := rank_inclusion tr d.ne
    exact ⟨p.val,image_pair_l Subtype.val full hp,
      Tc_d.image_l (ZF.models_kpi_l k) (ZF.models_kpi_l Z) Subtype.val
        (fun _ _ eq => Subtype.ext eq) full tc⟩
  exact ⟨b,t,rfl,up.unique Z s,h⟩

/-- Only the particular witness level must be OD. In particular this
does not require the seed itself to be OD. -/
def LevelODAt (B R T Y : M.Domain) : Prop :=
  ∀ b r t : K.Domain, b.val = B → r.val = R → t.val = T →
    Seed (M := K) b r t → ∀ y : (relativeModel k t).Domain,
      y.val.val = Y → Od_d (M := relativeModel k t) y

/-- Only UB tests for spaces in the cut are needed. The ordinal of
the Jensen level is bounded using an internal surjection in M.
No OD code from M is passed as an ordinal parameter in K. -/
theorem capture_from_coded_level {w r g x : K.Domain} {B T β Y f : M.Domain}
    (real : Baire_d J w r) (good : TopGamma (M := K) w r g) (hx : K.mem x r)
    (levelOD : LevelODAt Z d k B r.val T Y)
    (sub : M.MemberSubset B r.val)
    (ub : ∀ X τ l, M.mem X d.X → Topology (M := M) X τ →
      Continuous (M := M) w.val r.val X τ l →
      ∃ F, BaireCertificate (M := M) w.val r.val B X τ l F)
    (s : Seed (M := M) B r.val T)
    (fn : M.IsSetFunctionFromTo I f r.val β)
    (onto : M.IsSetSurjectiveOnto I f r.val β)
    (lev : Ja_d (M := M) T β Y) (law : DefinedOn (M := M) Y x.val) :
    RealCapture k r g x := by
  obtain ⟨θ,ht⟩ := theta_exists Z r.val
  have lt := surjection_below_theta Z ht lev.1 fn onto
  have low := (v_ordinal_l I d.rank).transitive θ (theta_below_cut Z d k ht) β lt
  obtain ⟨b,t,rfl,rfl,seed⟩ := seed_at_cut Z d k sub s
  have bg := (good b).mpr ⟨fun y h => sub y.val h,cut_ub_local Z d k ub⟩
  obtain ⟨a,y,_,ey,h,localDef⟩ := level_down Z d k low lev law
  exact level_capture k real hx bg seed h localDef (levelOD b r t rfl rfl rfl seed _ ey)

#print axioms level_capture
#print axioms capture_from_coded_level
end UltimateL.Intro.RankMarker
