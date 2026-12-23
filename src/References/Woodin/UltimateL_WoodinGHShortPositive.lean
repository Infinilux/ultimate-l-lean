import UltimateL_WoodinGHShortSlice

/-! A positive instance evaluated on a stable space can be read in the
original full assignment table. The original table is already inside Y. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

open Pmax
variable {D E H G P R i j n r s m k c e f g u v x y z p q t l α : M.Domain}

def GhShortAt (T w X e a s x : M.Domain) : Prop :=
  ∃ D, M.mem D T ∧ GhStableSpace Z w X D ∧ GhFixedLocal Z T w X e a s x D

def GhShortLocal (T w X e a s x : M.Domain) : Prop :=
  GhShortAt Z T w X e a s x ∧ ∀ y, M.mem y T → GhShortAt Z T w X e a s y → y = x

theorem gh_short_mono (ty : M.MemberSubset T Y)
    (h : GhShortAt Z T w X e a s x) : GhShortAt Z Y w X e a s x := by
  obtain ⟨D,dt,cl,loc⟩ := h
  exact ⟨D,ty D dt,cl,gh_fixed_local_mono Z ty loc⟩

set_option maxHeartbeats 1900000 in
theorem gh_short_raise (ty : M.TransitiveSet Y) (space : GhRelativeAssignments Z Y w X E)
    (original : GhFixedLocal Z Y w X e a s x E) (short : GhShortAt Z Y w X e a s y) :
    GhFixedLocal Z Y w X e a s y E := by
  obtain ⟨D,dy,cl,c,V,n,f,g,m,F,k,G,L,cy,vy,ny,fy,gy,my,Fy,ky,_,_,sm,yx,nw,par,fill,up,
    prog,ev,kl,gl⟩ := short
  obtain ⟨c',R,_,_,_,m',F',k',H,B,_,_,_,_,_,_,_,_,hy,by',sm',_,_,_,_,_,prog',tab,kb,_⟩ := original
  obtain ⟨ec,er⟩ := smem_unique_l J Z.1 sm sm'
  subst c'
  subst R
  obtain ⟨em,ef,ek⟩ := sformula_unique_l J Z.1 prog prog'
  subst m'
  subst F'
  subst k'
  have km := prog.2.2
  obtain ⟨o,ko⟩ := (prog.2.1.2.1.2.2 k).mp km
  have gd := ((seval_row_l J Z prog.2.1 ev ko kl g).mp gl).1
  have eq := gh_short_semantics Z cl (gh_short_into Z ty dy cl space) prog.2.1 ev tab km gd
  exact ⟨c,V,n,f,g,m,F,k,H,B,cy,vy,ny,fy,gy,my,Fy,ky,hy,by',sm,yx,nw,par,fill,up,
    prog,tab,kb,(ssat_value_l J Z tab kb g).mp (eq.mp ⟨G,L,ev,kl,gl⟩)⟩

#print axioms gh_short_mono
#print axioms gh_short_raise
end UltimateL.Intro.RankMarker
