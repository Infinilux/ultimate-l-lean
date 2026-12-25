import UltimateL_WoodinIssue30FullMatch
/-!
# Actual ZFC names on bounded restrictions of the one full filter

The ZFC backgrounds are genuine cofinal rank cuts, not a ZFC
assumption on the entire finite-reflection hull W.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open Steel67 FiniteShell Relative
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k


variable {C} {Φ : List Lr_formula} {D : Collapses C w X Y Φ} {R : List Request} {ψ : Rt_form_m 4}
namespace SmallFactor
variable (s : SmallFactor D Λ V b R ψ)


open UltimateL.Sealing
variable (hw : M.IsOmega w) (q : OnStages Φ)
  (t u : s.stages.Stage) (ut : D.left.mem u.height t.height)
local_alias "Lₜ" => s.localGround hw q t
local_alias "zₜ" => ZFC.models_zf_l (s.level_zfc hw q t)
local_alias "iₜ" => kp_pair_l (ZF.modelsKP zₜ)
local_alias "nₜ" => s.levelOmega hw q t
local_alias "Qᵤ" => s.localTower hw q t u ut
local_alias "Gᵤ" => s.localFilter hw q t u
local_alias "eₜ" => s.levelMap hw q t


def LevyValue (G x : M.Domain) : Prop :=
  ∃ (t : s.stages.Stage),
    let L := s.localGround hw q t
    let z := ZFC.models_zf_l (s.level_zfc hw q t)
    let e := s.levelMap hw q t
    ∃ (a A P S : L.Domain) (H : M.Domain), D.left.mem (e.map a) s.stages.l ∧
      Levy z (s.levelOmega hw q t) a A P S ∧
      (∀ d, M.mem d H ↔ M.mem d P.val ∧ M.mem d G) ∧
      Generic_d L P S P (fun c => M.mem c.val H) ∧
      ∃ τ, Name_d L P τ ∧ Fn_value_d z (s.ambient hw q t).map P S P
        (s.levelOmega hw q t) τ (fun c => M.mem c.val H) x

theorem ordinary_names {a A P S : Lₜ.Domain} {H x : M.Domain}
    (lev : Levy zₜ nₜ a A P S)
    (sub : M.MemberSubset H P.val) (g : Generic_d Lₜ P S P (fun c => M.mem c.val H))
    (real : Fn0_d (M:=M) w w x) :
    ReadsReal D s.native H x ↔ ∃ τ, Name_d Lₜ P τ ∧ Fn_value_d zₜ
      (s.ambient hw q t).map P S P nₜ τ (fun c => M.mem c.val H) x := by
  have z := zₜ
  obtainₛ J,sq := ⟪nₜ × nₜ⟫ using iₜ
  have full := image_product_l (hEN:=s.native.1) (hPN:=KP.exists_pair s.native)
    eₜ.map eₜ.inj eₜ.full sq
  have cut := Table.restrict (e:=D.groundMap) (i:=s.ambient hw q t)
    (s.level_zfc hw q t) s.native (s.level_rich hw q t) (fun _ => rfl)
    (G:=fun p => M.mem p.val H) J P (fun _ h => sub _ h) x
  have result := cut.trans (Table.fn_value k zₜ (s.ambient hw q t) sq (Levy.poset zₜ lev) g real)
  constructor
  · rintro ⟨B,prod,read⟩
    have eq := product_unique s.native prod full
    subst B
    exact result.mp read
  · exact fun h => ⟨eₜ.map J,full,result.mpr h⟩

theorem ordinary_upper {x G : M.Domain} (real : Fn0_d (M:=M) w w x)
    (read : s.LevyValue hw q G x) : s.BoundedRead G x := by
  obtain ⟨u,a,A,P,S,H,al,lev,cut,gen,name⟩ := read
  have std := (s.level_rich hw q u).standard (s.level_zfc hw q u) s.native lev
  have sub : M.MemberSubset H P.val := fun d h => ((cut d).mp h).1
  exact ⟨_,_,_,_,H,al,std,cut,(s.ordinary_names hw q u lev sub gen real).mpr name⟩

theorem ordinary_lower {x G : M.Domain} (real : Fn0_d (M:=M) w w x)
    (read : s.Captured G x) : s.LevyValue hw q G x := by
  obtain ⟨β,P,H,_,f,cut,tab⟩ := read _ s.stages.top.2.1
  obtain ⟨u,bu⟩ := s.above_one f.1.1
  obtain ⟨t,ut⟩ := s.later u
  obtain ⟨a,A,Q,S,rfl,rfl,lev,gen⟩ := s.open_prefix hw q t u ut f.1 bu
  exact ⟨t,a,A,Q,S,H,f.1.1,lev,cut,gen,
    (s.ordinary_names hw q t lev f.1.2.1 gen real).mp tab⟩

theorem FullMatch.values {s : SmallFactor D Λ V b R ψ} (hw : M.IsOmega w) (q : OnStages Φ)
    {Q : D.right.Domain} {A B S : D.left.Domain} {G : M.Domain} (h : s.FullMatch Q A B S G)
    (x : M.Domain) :
    M.mem x Q.val ↔ Fn0_d (M:=M) w w x ∧ s.LevyValue hw q G x := by
  constructor
  · intro z
    have real := ((h.exact x).mp z).1
    exact ⟨real,s.ordinary_lower hw q real (h.cofinal x z)⟩
  · exact fun z => (h.exact x).mpr ⟨z.1,s.ordinary_upper hw q z.1 z.2⟩

end SmallFactor
#print axioms SmallFactor.ordinary_names
#print axioms SmallFactor.FullMatch.values
end UltimateL.Intro.WeakCollapse.Steel66
