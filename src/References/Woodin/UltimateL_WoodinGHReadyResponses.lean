import UltimateL_WoodinGHSelectedLimit
import UltimateL_WoodinGHPointPrograms
import UltimateL_WoodinGHProgramUpdate
import UltimateL_WoodinGHSplitNames

/-! A single table for all continuous responses is in the actual selected level.
Only the native bounded basis test is used, not ZF inside the level. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R P C F η T S B β a b t u L H x y p q c X f g N z D E : M.Domain}

set_predicate GhLocalResponse / ghLocalResponse_m (w R X W U V E d r) in M :=
  ⟪∃ q ∈ X, ∃ y ∈ R, kpair0_sat_l(r,q,y) ∧ ∃ c ∈ R, ∃ x ∈ R,
    kpair0_sat_l(q,c,x) ∧ Decodes(w,W,U,V,E,d,c,x,y,x)⟫

theorem ghLocalResponse_delta {n} (w R X W U V E d r : Term n) :
    (ghLocalResponse_m w R X W U V E d r).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (decodes_delta ..))))))

set_option maxHeartbeats 1800000 in
theorem gh_ready_responses (real : Baire_d J w R) (tr : M.TransitiveSet T)
    (rs : M.mem R S) (st : M.mem S T) (trS : M.TransitiveSet S)
    (ready : GhReadyAt (M:=M) S T st) :
    ∃ P, M.mem P T ∧ GhResponses (M:=M) w R P := by
  obtain ⟨_,lim,lev,_,_⟩ := gh_ready_limit Z tr st ready
  have rud := plain_jensen_limit_rud Z lim lev
  have rt := tr S st R rs
  obtain ⟨_,_,wt,_⟩ := gh_rud_closed_real_core Z real rud rt
  obtain ⟨b,h,_,bt,bu,bv,be,bd⟩ := gh_basis_of_native Z real tr st rs wt ready.2.2
  have eq := h.reals.1.eq_l Z.1 real.1
  subst w
  let w := b.w
  obtain ⟨X,xt,prod⟩ := rud.exists_l K .prod rt rt rt
  obtain ⟨_,yt,prod'⟩ := rud.exists_l K .prod xt rt rt
  let φ : Delta0UnarySchema 8 := {
    code := closedₛ ghLocalResponse_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest
    delta0 := deltaₛ ghLocalResponse_delta .. }
  let ρ : Env M 8 := ⟨fun i => [w,R,X,b.T,b.U,b.V,b.E,b.d].get i,fun _ => w⟩
  obtain ⟨P,ut,rd⟩ := plain_jensen_limit_separation Z lim trS lev yt φ ρ
    (Fin.cases wt (Fin.cases rt (Fin.cases xt (Fin.cases bt (Fin.cases bu (Fin.cases bv (Fin.cases be (Fin.cases bd (fun i => i.elim0)))))))))
  have law r : φ.toUnarySchema.denote ρ r ↔ GhLocalResponse w R X b.T b.U b.V b.E b.d r := by
    simp only [schema_read,φ,ghLocalResponse_sat_l Z.1]
    rfl
  refine ⟨P,ut,fun f mf => ?_⟩
  have cf := (gh_continuous_iff_prefix_map Z h.reals h.finite).mpr mf
  obtain ⟨c,cr,code⟩ := continuous_baire_graph_real_code Z h cf
  refine ⟨c,cr,fun x y xr yr => ?_⟩
  constructor
  · rintro ⟨q,cx,r,qy,rp⟩
    obtain ⟨_,_,_,_,pair,_,_,_,_,tag,hit⟩ := (law r).mp ((rd r).mp rp).2
    obtain ⟨rfl,rfl⟩ := J.injective qy pair
    obtain ⟨rfl,rfl⟩ := J.injective cx tag
    exact (code _ xr _ yr _ xr).mp hit
  · intro xy
    obtain ⟨q,cx⟩ := J.total c x
    obtain ⟨r,qy⟩ := J.total q y
    have qx := (prod q).mpr ⟨c,x,cr,xr,cx⟩
    exact ⟨q,cx,r,qy,(rd r).mpr ⟨(prod' r).mpr ⟨q,y,qx,yr,qy⟩,
      (law r).mpr ⟨q,qx,y,yr,qy,c,cr,x,xr,cx,(code x xr y yr x xr).mpr xy⟩⟩⟩

#print axioms gh_ready_responses
end UltimateL.Intro.RankMarker
