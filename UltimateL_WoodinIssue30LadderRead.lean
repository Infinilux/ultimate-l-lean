import UltimateL_WoodinIssue30FactorQuery
/-!
# Tower-to-factor correctness at a real already identified in the common ambient model

The bit may be queried at an arbitrary new real. The sole signed
window is on the original full collapse; all prefix witnesses are
extracted here. The comparison does not assume W[Gδ] = W[Hα].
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
open Symmetric SmallStep
namespace TwinGround
variable {C} (F : TwinGround M w Λ pack)
local_alias "zN" => ZFC.models_zf_l F.cn
local_alias "zW" => ZFC.models_zf_l F.cw
local_alias "zK" => ZFC.models_zf_l F.ck
local_alias "kN" => ZF.modelsKP zN
local_alias "kW" => ZF.modelsKP zW
local_alias "kK" => ZF.modelsKP zK
local_alias "G" => F.genericFilter
variable {A P R : F.W.Domain}
local_alias "E" => extension_l F.W zW P R P G
variable {X₀ B S : M.Domain} {H : M.Domain → Prop}
local_alias "T" => extension_l M Z B S B H
open Window
variable (ψ : Rt_form_m 4) (q : Packet F.W)


variable {δ Q V' a t : F.W.Domain} {L : F.N.Domain}
  (s : Ladder kW F.u F.j F.n F.l a t F.H L)
  (v : TowerView F.cw F.n δ V' Q (StageCut F.u L Q))
  (wd : Woodin_d (kp_pair_l kW) δ) (dl : F.W.mem δ F.l)
  (nw : F.W.IsOmega F.n) (lim : F.W.IsLimitOrdinal F.l) (cof : Unbounded F.cw F.l)
  (high : Levy zW F.n F.l A P R) (gen : Generic_d F.W P R P G)
  (d : FullMap E F.N) (base : ∀ a x, Gval_d F.W P R P G a x → d.map x = F.u.map a)
  (i : F.W.Domain → E.Domain) (ci : ∀ a, Gval_d F.W P R P G a (i a))
  {U : E.Domain} (read : ReadsStar F.cw F.n F.l P R G U) (eqQ : d.map U = F.v.map F.Q)
  (l : List Request)
  (works : ∀ D : Diagram, Admits D l → Input ψ D → FiniteShell.Output ψ D)
  {b : Bool} (sat : Formula.satisfies ((q.map i).row (i F.n) U) (ask ψ l b))
include s wd dl nw lim cof high gen base ci read eqQ works sat in
set_option maxHeartbeats 3100000 in
theorem ladder_read (m : FullMap v.ext F.N)
    (over : ∀ z, m.map (v.j.map z) = F.u.map z)
    {x : v.ext.Domain} {z : F.K.Domain}
    (rx : Fn0_d (M:=v.ext) (v.j.map F.n) (v.j.map F.n) x)
    (rz : F.K.mem z F.Q) (same : m.map x = F.v.map z) :
    (issue30VirtualReadSchema ψ).denote (image_env_l v.j.map (args5 q)) x ↔
    (issue30VirtualReadSchema ψ).denote (image_env_l F.j (args5 q)) z := by
  have signal : Signal F.cw F.n F.l P R ψ l q := ⟨G,gen,i,U,b,ci,read,sat⟩
  have stability γ (gl : F.W.mem γ F.l) :=
    stable F.cw nw lim s.low cof high ψ l q works signal gl
  have here : F.N.mem (F.v.map z) (d.map U) := eqQ.symm ▸ F.v.mem.mpr rz
  obtain ⟨r,hr,er⟩ := (d.full U _).mp here
  obtain ⟨α,A',B',S',al,low,_,born⟩ := (read r).mp hr
  obtain ⟨small,h,keep⟩ := levy_step F.cw low high (lim.1.mem al) (lim.1.transitive _ al) nw gen
  obtain ⟨y,u,cu,ry,rfl⟩ := (born_iff zW keep r).mp born
  obtain ⟨j,cj⟩ := check_embedding zW (Levy.poset zW low) small
  obtain rfl := (cj F.n).unique_l (Levy.poset zW low) zW small cu
  let T' := extension_l F.W zW B' S' B' (cut B' G)
  let f : FullMap T' E := ⟨h,keep.inj,keep.full⟩
  have onBase a : Gval_d F.W P R P G a (f.map (j.map a)) := by
    obtain ⟨p,u,hp,ck,val⟩ := cj a
    exact ⟨p,u,hp.2,ck,keep.values _ _ val⟩
  have aligned := s.compare v wd dl zN F.range low al small (fun _ => Iff.rfl)
    j cj (f.composed d) (fun a => base _ _ (onBase a)) m over stability ry rx
    (er.trans same.symm)
  have id : i = f.map ∘ j.map :=
    funext fun a => (ci a).unique_l (Levy.poset zW high) zW gen (onBase a)
  subst i
  obtain ⟨c,asky⟩ := retarget ψ (q.map (f.map ∘ j.map)) _ _ l sat (f.map y)
  have left := read_at_prefix F.cw nw lim cof al low high gen small rfl
    j cj s.low ψ l q works f onBase read c ry asky
  have right := F.compare_factor_real ψ q (preserves_zf_l (Levy.poset zW high) zW gen)
    nw d (f.map ∘ j.map) U (fun a => base _ _ (ci a)) eqQ l works (y:=f.map y) er c asky
  exact aligned.symm.trans (left.trans right.symm)

end TwinGround
#print axioms TwinGround.ladder_read
end UltimateL.Intro.WeakCollapse.Steel66
