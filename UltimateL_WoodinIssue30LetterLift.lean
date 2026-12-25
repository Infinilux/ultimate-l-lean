import UltimateL_WoodinIssue30VirtualPsi
/-!
# Issue 30: move a projected chart from S to the image tree

The internal graph J is required only on ordinal letters in use.
Finite natural data are unchanged. The witness sequence in the
source projection need not be old or in the domain of the small
elementary embedding. It is recomposed inside the comparison model.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


structure Issue30LetterLift (w S T J Y : M.Domain) : Prop where
  fn : Structure.IsSetFunction I J
  node : ∀ t, M.mem t S → ∀ n, M.mem n w → ∀ x r A R F,
    Issue30Pack (M:=M) t x r A R F → Issue30Width (M:=M) n x →
    ∃ s b, M.mem s T ∧ Issue30Pack (M:=M) s x b A R F ∧
      ∀ i α, Entry_d M i α r → ∃ β, M.mem β Y ∧ Entry_d M α β J ∧ Entry_d M i β b

set_option maxHeartbeats 1700000 in
theorem issue30_lift_chart {w S T J Y h A R F : M.Domain} (hw : M.IsOmega w)
    (fh : Structure.IsSetFunctionFromTo I h w w) (typed : Issue30Typed Z w T)
    (lift : Issue30LetterLift Z w S T J Y) (chart : Issue30Chart Z S w h A R F) :
    Issue30Chart Z T w h A R F := by
  obtain ⟨frame,r,fr,dr,_,rows⟩ := chart
  have total {i α} (ia : Entry_d M i α r) :
      ∃ β, M.mem β Y ∧ Entry_d M α β J ∧ M.IsOrdinal β := by
    obtain ⟨n,su,nw⟩ := hw.1.2 i ((dr i).mpr ⟨α,ia⟩)
    obtain ⟨t,ts,c,d,e,x,p,B,U,D,k₁,k₂,k₃,k₄,cx,cp,_⟩ := rows n nw
    have wx := issue30_cut_width Z ((hw.isOrdinal (ZF.modelsKP Z)).transitive n nw) fh.2.1 cx
    obtain ⟨s,b,st,pack,move⟩ := lift.node t ts n nw x p B U D ⟨c,d,e,k₁,k₂,k₃,k₄⟩ wx
    obtain ⟨β,by',ab,ib⟩ := move i α ((cp.2 i α).mpr ⟨su.predecessor_mem,ia⟩)
    exact ⟨β,by',ab,(typed s st n nw x b B U D pack wx).2.2.2.1 i β ib⟩
  obtainₛ (point) u, fu, graph := ⟪i ∈ w ↦ β ∈ Y |
    ∃ α, entry_sat_l(i,α,r) ∧ entry_sat_l(α,β,J)⟫ using I
  case value =>
    intro i iw
    obtain ⟨α,ia⟩ := (dr i).mp iw
    obtain ⟨β,by',ab,_⟩ := total ia
    refine ⟨β,by',⟨α,ia,ab⟩,?_⟩
    rintro l ⟨a,ia',al⟩
    obtain rfl := fr.2 _ _ _ ia ia'
    exact lift.fn.2 _ _ _ ab al
  refine ⟨frame,u,fu.1,fu.2.1,?_,?_⟩
  · intro i β ib
    obtain ⟨_,α,ia,ab⟩ := (graph i β).mp ib
    obtain ⟨l,_,al,ol⟩ := total ia
    exact (lift.fn.2 _ _ _ al ab) ▸ ol
  · intro n nw
    obtain ⟨t,ts,c,d,e,x,p,B,U,D,k₁,k₂,k₃,k₄,cx,cp,rest⟩ := rows n nw
    have sub := (hw.isOrdinal (ZF.modelsKP Z)).transitive n nw
    have wx := issue30_cut_width Z sub fh.2.1 cx
    obtain ⟨s,b,st,pack,move⟩ := lift.node t ts n nw x p B U D ⟨c,d,e,k₁,k₂,k₃,k₄⟩ wx
    obtain ⟨_,fb,db,_⟩ := typed s st n nw x b B U D pack wx
    obtain ⟨j,l,m,h₁,h₂,h₃,h₄⟩ := pack
    refine ⟨s,st,j,l,m,x,b,B,U,D,h₁,h₂,h₃,h₄,cx,⟨fb.1,?_⟩,rest⟩
    intro i β
    constructor
    · intro ib
      have ni := (db i).mpr ⟨β,ib⟩
      obtain ⟨α,ia⟩ := (dr i).mp (sub i ni)
      obtain ⟨b',_,ab,ib'⟩ := move i α ((cp.2 i α).mpr ⟨ni,ia⟩)
      obtain rfl := fb.2 _ _ _ ib ib'
      exact ⟨ni,(graph i β).mpr ⟨sub i ni,α,ia,ab⟩⟩
    · rintro ⟨ni,ib⟩
      obtain ⟨_,α,ia,ab⟩ := (graph i β).mp ib
      obtain ⟨b',_,ab',ib'⟩ := move i α ((cp.2 i α).mpr ⟨ni,ia⟩)
      exact lift.fn.2 _ _ _ ab' ab ▸ ib'

theorem issue30_lift_rank {w S T J Y h ξ z : M.Domain} (hw : M.IsOmega w)
    (fh : Structure.IsSetFunctionFromTo I h w w) (typed : Issue30Typed Z w T)
    (lift : Issue30LetterLift Z w S T J Y) (hit : Issue30AtRank Z w S h ξ z) :
    Issue30AtRank Z w T h ξ z := by
  obtain ⟨A,R,F,a,chart,index,label⟩ := hit
  exact ⟨A,R,F,a,issue30_lift_chart Z hw fh typed lift chart,index,label⟩

#print axioms issue30_lift_chart
#print axioms issue30_lift_rank
end UltimateL.Intro.WeakCollapse
