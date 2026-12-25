import UltimateL_WoodinIssue30StarCover
/-!
# Exact signed reading of the original successful set throughout R*

No assertion is made about arbitrary reals outside R*. In particular,
no regularity of the limit is required.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y pack : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Symmetric Window
variable {X₀ B S : M.Domain} {H : M.Domain → Prop}
local_alias "T" => extension_l M Z B S B H
variable (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Λ) (wl : M.mem w Λ)
  (cof : Unbounded C Λ) (ψ : Rt_form_m 4)
  (L : Levy Z w Λ X₀ B S) (orig : Generic_d M B S B H)
  (j : FullMap M T) (ground : ∀ z, Gval_d M B S B H z (j.map z))
  (s p x f g : M.Domain)
  {D : Structure.{0}} (zd : D.Models ZF) (d : FullMap D T) (m : Env D 10)
  (old : Formula.satisfies m (fromLeft_m ψ))
  (origR : ReadsStar C w Λ B S H (d.map (m.bound 3)))
  (tree : d.map (m.bound 2) = j.map s)
  (cond : d.map (m.bound 4) = j.map p) (px : d.map (m.bound 5) = j.map x)
  (pf : d.map (m.bound 6) = j.map f) (pg : d.map (m.bound 7) = j.map g)
local_alias "τ" => issue30FiniteSchema ψ
local_alias "σ" => issue30PointedSchema τ
local_alias "addr" => issue30AddressSchema τ
local_alias "target" => issue30PositionSchema issue30VirtualSchema addr

local_alias "χ" => issue30VirtualReadSchema ψ
local_alias "row₅" => issue30Args p s x f g




local_alias "zT" => preserves_zf_l (Levy.poset Z L) Z orig
local_alias "J" => kp_pair_l (ZF.modelsKP zT)
local_alias "E" => d.map (m.bound 9)
local_alias "Rstar" => d.map (m.bound 3)

variable {R₀ A₀ B₀ Y₀ D₀ T₀ S₀ : M.Domain}
  (pair : GroundPair Z w R₀ A₀ B₀ Y₀ D₀ T₀ S₀)
  (ex : Issue30Exact χ row₅ w A₀)
  (all : ∀ P V, M.CardinalLess I P Λ → Cond_order_d M P V P →
    QComplements (M:=M) P V w Y₀ D₀ T₀ S₀)

include zd old in
theorem original_subset : T.MemberSubset E Rstar := by
  obtain ⟨_,baire,_,_,_,win⟩ := (fromLeft_sat_l ψ zd m).mp old
  have sub := ((issue30_psi_identified zd _ _ win win).2.2 _ _ baire).1
  intro x hx
  obtain ⟨y,hy,rfl⟩ := (d.full _ x).mp hx
  exact d.mem.mpr (sub y hy)

include hw lim wl cof L orig ground zd old origR tree cond px pf pg pair ex in
set_option maxHeartbeats 2200000 in
theorem rstar_sign {y : T.Domain} (hy : T.mem y Rstar)
    (bit : Bool) (hit : Tp_projection_d J (j.map w) (j.map w) (j.map Y₀) (j.map D₀)
      (j.map (side bit T₀ S₀)) y) :
    T.mem y E ↔ bit = true := by
  obtain ⟨ω,β,_,pos⟩ := ground_position C hw ψ L orig j ground zd d m old
  obtain ⟨l,works⟩ := finite_comparison ψ
  let a : Packet M := ⟨s,p,x,f,g,β,x⟩
  have right : ¬ (T.mem y E ↔ (!bit) = true) := by
    intro opp
    apply no_clash C hw lim wl cof ψ L orig j.map ground Rstar origR a pair ex l works bit
    refine ⟨y,hy,hit,?_⟩
    apply ask_of_original zd ψ l (!bit) _ d m old _ opp
    exact Fin.cases ω (Fin.cases tree (Fin.cases rfl (Fin.cases cond (Fin.cases px
      (Fin.cases pf (Fin.cases pg (Fin.cases pos (fun i => i.elim0))))))))
  cases bit <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,iff_true,
    iff_false] at right ⊢
  · exact right
  · exact Classical.byContradiction right

include hw lim wl cof L orig ground zd old origR tree cond px pf pg pair ex all in
set_option maxHeartbeats 2300000 in
theorem rstar_reading (y : T.Domain) :
    (T.mem y E ↔ StandardRStar Z w Λ B S H y ∧
      Tp_projection_d J (j.map w) (j.map w) (j.map Y₀) (j.map D₀) (j.map T₀) y) ∧
    (T.mem y Rstar ∧ ¬ T.mem y E ↔ StandardRStar Z w Λ B S H y ∧
      Tp_projection_d J (j.map w) (j.map w) (j.map Y₀) (j.map D₀) (j.map S₀) y) := by
  have one (h : T.mem y Rstar) :=
    rstar_sign C hw lim wl cof ψ L orig j ground s p x f g zd d m old origR tree cond
      px pf pg pair ex h
  have sub := original_subset C ψ zd d m old
  constructor
  · constructor
    · intro h
      have hr := sub y h
      have st := (origR y).mp hr
      refine ⟨st,?_⟩
      obtain ⟨b,br⟩ := rstar_cover C hw lim cof L orig j ground pair all st
      obtain rfl := (one hr b br).mp h
      exact br
    · rintro ⟨st,path⟩
      exact (one ((origR y).mpr st) true path).mpr rfl
  · constructor
    · rintro ⟨hr,h⟩
      have st := (origR y).mp hr
      refine ⟨st,?_⟩
      obtain ⟨b,br⟩ := rstar_cover C hw lim cof L orig j ground pair all st
      cases b
      · exact br
      · exact (h ((one hr true br).mpr rfl)).elim
    · rintro ⟨st,path⟩
      have hr := (origR y).mpr st
      exact ⟨hr,fun h => Bool.false_ne_true ((one hr false path).mp h)⟩

#print axioms original_subset
#print axioms rstar_sign
#print axioms rstar_reading
end UltimateL.Intro.WeakCollapse.Steel66
