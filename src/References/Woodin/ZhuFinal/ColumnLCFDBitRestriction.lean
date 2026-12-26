import ColumnLCFDScopedCoding
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- The local interpreter may lose some paths; it never gains an
incorrect output. If every local fiber is still hit, the signed
ordinal subset is read literally, with both positive and negative
decisions. -/
theorem bit_code_prefix_exact {w R κ δ F F' G' U U' a e A S:M.Domain}
    (real:Baire_d I w R)
    (ff:M.IsSetFunction I F)
    (fsub:∀x i,Rd_entry_d x i F'→Rd_entry_d x i F)
    (usub:∀x y,Rd_entry_d x y U'→Rd_entry_d x y U)
    (gc:VpPairNorm Z w R δ F' G')
    (ct:VpBitTest Z w R κ F a S A)
    (safe:GhSafe (M:=M) R U A e)
    (hit:∀i,M.mem i δ→GhMeets (M:=M) R G' U' e i):
    ∀i,M.mem i δ→(M.mem i S↔
      ∃r,M.mem r R∧Rd_entry_d e r U'∧∃y,M.mem y R∧GhSplit Z w r y a∧Rd_entry_d y i F'):=by
  intro i ii
  constructor
  · intro is
    obtain ⟨r,rr,re,ri⟩:=hit i ii
    obtain ⟨_,_,y,yr,z,zr,tr,yi⟩:=(gc.2 r i).mp ri
    obtain ⟨_,y',y'r,z',z'r,tr',j,jκ,yj,bit⟩:=(ct r).mp (safe r rr (usub e r re))
    obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 tr tr'
    obtain rfl:=ff.2 y i j (fsub y i yi) yj
    have za:=Z.1.eq_of_same_members _ _ (bit.mp is)
    exact ⟨r,rr,re,y,yr,za ▸ tr,yi⟩
  · rintro ⟨r,rr,re,y,yr,tr,yi⟩
    obtain ⟨_,y',y'r,z',z'r,tr',j,jκ,yj,bit⟩:=(ct r).mp (safe r rr (usub e r re))
    obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 tr tr'
    obtain rfl:=ff.2 y i j (fsub y i yi) yj
    exact bit.mpr (fun _=>Iff.rfl)

theorem bit_code_decoded_exact {w R κ δ F F' G' U U' a e A S S':M.Domain}
    (real:Baire_d I w R)
    (ff:M.IsSetFunction I F)
    (fsub:∀x i,Rd_entry_d x i F'→Rd_entry_d x i F)
    (usub:∀x y,Rd_entry_d x y U'→Rd_entry_d x y U)
    (gc:VpPairNorm Z w R δ F' G')
    (ct:VpBitTest Z w R κ F a S A)
    (safe:GhSafe (M:=M) R U A e)
    (dec:LCDecodedSubset C w R δ F' G' U' a e S'):
    ∀i,M.mem i S'↔M.mem i δ∧M.mem i S:=by
  intro i
  exact (dec.2 i).trans (and_congr_right fun ii=>
    (bit_code_prefix_exact C real ff fsub usub gc ct safe dec.1 i ii).symm)

theorem bit_code_original_decode {w R κ F G U a e A S:M.Domain}
    (real:Baire_d I w R)
    (ff:M.IsSetFunction I F) (ss:M.MemberSubset S κ)
    (gc:VpPairNorm Z w R κ F G)
    (ct:VpBitTest Z w R κ F a S A)
    (safe:GhSafe (M:=M) R U A e)
    (hit:∀i,M.mem i κ→GhMeets (M:=M) R G U e i):
    LCDecodedSubset C w R κ F G U a e S:=by
  refine ⟨hit,fun i=>⟨?_,?_⟩⟩
  · intro is
    exact ⟨ss i is,(bit_code_prefix_exact C real ff (fun _ _ h=>h) (fun _ _ h=>h) gc ct safe hit i (ss i is)).mp is⟩
  · rintro ⟨ik,h⟩
    exact (bit_code_prefix_exact C real ff (fun _ _ h=>h) (fun _ _ h=>h) gc ct safe hit i ik).mpr h

#print axioms bit_code_prefix_exact
#print axioms bit_code_decoded_exact
#print axioms bit_code_original_decode
end UltimateL.RouteCol.LCFD
