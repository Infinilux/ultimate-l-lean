import UltimateL_WoodinIssue30Overlap
/-!
# Issue 30: honest positive observations and re-separation on the other side

Only the chosen old parameters S,ξ,w and one old real y occur in the
observation. No reference to an external set appears in the bounded
model's Separation. Different digit queries may use different lower
conditions. A single witnessing condition suffices to test all generic
extensions containing it.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


variable (mark : UnarySchema 3) (addr : UnarySchema 2)
set_predicate Issue30Obs / issue30Obs_m (S H w ξ y) in M using Z.1 :=
  ⟪∃ z, issue30Label_sat_l[mark] (S,H,ξ,z) ∧
    ∃ i ∈ w, issue30Addr_sat_l[addr] (H,i,y) ∧ Issue30Bit(i,z)⟫

noncomputable def issue30ObsSchema : UnarySchema 4 :=
  ⟨Definitional.ClosedFormula.of_open
    (issue30Obs_m mark addr (.bound 1) .newest (.bound 2) (.bound 3) (.bound 4))
    (issue30Obs_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl)⟩

def issue30ObsArgs (S w ξ y : M.Domain) : Env M 4 :=
  ⟨fun i => [S,w,ξ,y].get i,fun _ => S⟩

set_predicate Issue30May / issue30May_m (P V p S w ξ y) in M using (Extensional M) :=
  ⟪∃ q ∈ P, entry_sat_l(q,p,V) ∧ ∃ τ s t u a, name_sat_l(P,τ) ∧
    (∀ r b, entry_sat_l(r,b,τ) ↔ b ∈ P ∧ check_sat_l(q,b,r)) ∧
    check_sat_l(q,S,s) ∧ check_sat_l(q,w,t) ∧ check_sat_l(q,ξ,u) ∧ check_sat_l(q,y,a) ∧
    force_closed_read_l[⟨(issue30ObsSchema mark addr).code.erase,(issue30ObsSchema mark addr).code.closed⟩]
      (rowₛ[τ,s,t,u,a] ,P,V,P,q,q)⟫

variable {P V p S w ξ y : M.Domain} (O : Cond_order_d M P V P)
include O

theorem issue30_may_read (may : Issue30May mark addr P V p S w ξ y) :
    ∃ q, M.mem q P ∧ Entry_d M q p V ∧ ∀ G, ∀ _gen : Generic_d M P V P G, G q →
      let E := extension_l M Z P V P G
      ∀ k : M.Domain → E.Domain, (∀ a, Gval_d M P V P G a (k a)) →
      ∀ H, (∀ t, E.mem t H ↔ ∃ r, G r ∧ k r = t) →
        Issue30Obs mark addr (k S) H (k w) (k ξ) (k y) := by
  obtain ⟨q,hq,qp,τ,s,t,u,a,name,rules,cs,ct,cu,ca,force⟩ := may
  refine ⟨q,hq,qp,?_⟩
  intro G gen gq E k kg H read
  let v : Env M 4 := ⟨fun i => [s,t,u,a].get i,fun _ => p⟩
  let obs := issue30ObsSchema mark addr
  have names : Issue30Canonical P q (issue30ObsArgs S w ξ y) v τ :=
    ⟨name,rules,Fin.cases cs (Fin.cases ct (Fin.cases cu (Fin.cases ca (fun i => i.elim0))))⟩
  have val := issue30_names_value Z names O gen gq k kg H read
  have captured : Forces_d M P V P obs.code.erase (v.push τ) q := by
    apply (forces_env_l Z.1 _ obs.code.closed _ _ _ q).mp force
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (fun i => i.elim0)))))
  have hit := (forcing_closed_truth_l Z O gen _ obs.code.closed _ _ val).mp ⟨q,gq,captured⟩
  have yes := (UnarySchema.denote_iff obs _ _).mpr hit
  simp only [obs,issue30ObsSchema,schema_eval,issue30Obs_sat_l (preserves_zf_l O Z gen) mark addr] at yes
  exact yes

theorem issue30_may_intro (count : ∃ s : Nat → M.Domain, Function.Surjective s)
    {G : M.Domain → Prop} (gen : Generic_d M P V P G) (gp : G p)
    (k : M.Domain → (extension_l M Z P V P G).Domain)
    (kg : ∀ a, Gval_d M P V P G a (k a)) {H}
    (read : ∀ t, (extension_l M Z P V P G).mem t H ↔ ∃ r, G r ∧ k r = t)
    (seen : Issue30Obs mark addr (k S) H (k w) (k ξ) (k y)) :
    Issue30May mark addr P V p S w ξ y := by
  let obs := issue30ObsSchema mark addr
  have hit : obs.denote (image_env_l k (issue30ObsArgs S w ξ y)) H := by
    simp only [obs,issue30ObsSchema,schema_eval,issue30Obs_sat_l (preserves_zf_l O Z gen) mark addr]
    exact seen
  obtain ⟨q,t,ν,gq,qp,canonical,force⟩ := issue30_decide Z obs (issue30ObsArgs S w ξ y)
    O count gen gp k kg read hit
  refine ⟨q,(gen.proper q gq).1,qp,ν,t.bound 0,t.bound 1,t.bound 2,t.bound 3,canonical.1,
    canonical.2.1,canonical.2.2 0,canonical.2.2 1,canonical.2.2 2,canonical.2.2 3,?_⟩
  apply (forces_env_l Z.1 _ obs.code.closed _ _ _ q).mp force
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (fun i => i.elim0)))))

theorem issue30_reseparate {N : Structure.{0}} (ZN : N.Models ZF)
    (d : FullMap M N) (count : ∃ s : Nat → M.Domain, Function.Surjective s)
    {R : M.Domain} {X : N.Domain} (hp : M.mem p P) (sub : N.MemberSubset X (d.map R))
    (hits : ∀ q, M.mem q P → Entry_d M q p V →
      ∃ G, Generic_d M P V P G ∧ G q ∧
        ∃ (k : M.Domain → (extension_l M Z P V P G).Domain), ∃ H,
          (∀ a, Gval_d M P V P G a (k a)) ∧
          (∀ t, (extension_l M Z P V P G).mem t H ↔ ∃ r, G r ∧ k r = t) ∧
          ∀ r, M.mem r R →
            (Issue30Obs mark addr (k S) H (k w) (k ξ) (k r) ↔ N.mem (d.map r) X)) :
    ∃ D, M.MemberSubset D R ∧ d.map D = X := by
  obtainₛ D, law := ⟪r ∈ R | Issue30May[mark,addr] (P,V,p,S,w,ξ,r)⟫
  refine ⟨D,fun r dr => ((law r).mp dr).1,ZN.1.eq_of_same_members _ _ ?_⟩
  intro x
  constructor
  · intro xd
    obtain ⟨r,rd,rfl⟩ := (d.full _ _).mp xd
    obtain ⟨rr,may⟩ := (law r).mp rd
    obtain ⟨q,hq,qp,forced⟩ := issue30_may_read Z mark addr O may
    obtain ⟨G,gen,gq,k,H,kg,read,observed⟩ := hits q hq qp
    exact (observed r rr).mp (forced G gen gq k kg H read)
  · intro xx
    obtain ⟨r,rr,rfl⟩ := (d.full _ _).mp (sub x xx)
    obtain ⟨G,gen,gp,k,H,kg,read,observed⟩ := hits p hp (O.refl p hp)
    exact d.mem.mpr ((law r).mpr ⟨rr,issue30_may_intro Z mark addr O count gen gp k kg read
      ((observed r rr).mpr xx)⟩)

#print axioms issue30_may_read
#print axioms issue30_may_intro
#print axioms issue30_reseparate
end UltimateL.Intro.WeakCollapse
